// Charts of the simulations, drawn as SVG from `window.simulations`, which `lake exe simulate`
// writes. A figure with the attribute `data-chart="name"` gets the chart `charts[name]`.
(() => {
  "use strict";
  const NS = "http://www.w3.org/2000/svg";
  const SIMULATION = "var(--series-1)", THEOREM = "var(--series-2)", OTHER = "var(--series-3)";

  const svg = (tag, attrs = {}, parent) => {
    const e = document.createElementNS(NS, tag);
    for (const [k, v] of Object.entries(attrs)) e.setAttribute(k, v);
    if (parent) parent.appendChild(e);
    return e;
  };
  const html = (tag, className, parent, text) => {
    const e = document.createElement(tag);
    if (className) e.className = className;
    if (text !== undefined) e.textContent = text;
    if (parent) parent.appendChild(e);
    return e;
  };
  const round = (x, digits = 3) => String(Number(x.toFixed(digits)));
  const thousands = (x) => x.toLocaleString("en-US");

  // ---- The functions that the theorems give ----
  const normal = (x, mean = 0, sd = 1) =>
    Math.exp(-((x - mean) ** 2) / (2 * sd * sd)) / (sd * Math.sqrt(2 * Math.PI));
  const curve = (f, lo, hi, n = 200) =>
    Array.from({ length: n + 1 }, (_, i) => {
      const x = lo + ((hi - lo) * i) / n;
      return [x, f(x)];
    });
  const bins = (h) => {
    const width = (h.hi - h.lo) / h.density.length;
    return h.density.map((y, i) => [h.lo + i * width, h.lo + (i + 1) * width, y]);
  };

  // ---- A plot: axes, marks, legend, tooltip and table ----
  // `series` is a list of `{ name, kind, color, data }`, where `kind` is "line", "dots", "steps",
  // "bars" (with data `[left, right, y]`), "points" or "paths".
  function plot(figure, spec) {
    const root = html("div", spec.square ? "plot square" : "plot");
    figure.insertBefore(root, figure.querySelector("figcaption"));
    if (spec.title) html("div", "plot-title", root, spec.title);

    const named = spec.series.filter((s) => s.name);
    if (named.length > 1) {
      const legend = html("div", "legend", root);
      for (const s of named) {
        const item = html("span", "legend-item", legend);
        const key = html("span", `key key-${s.kind}`, item);
        key.style.setProperty("--key", s.color);
        html("span", "", item, s.name);
      }
    }
    if (spec.y.label) html("div", "y-label", root, spec.y.label);
    const frame = html("div", "plot-frame", root);
    const tooltip = html("div", "plot-tooltip", frame);
    tooltip.hidden = true;

    const draw = () => {
      frame.querySelector("svg")?.remove();
      const width = frame.clientWidth;
      const height = spec.square ? Math.min(width, 420) : spec.height ?? 300;
      const m = { top: 14, right: 16, bottom: 44, left: 54 };
      const right = spec.square ? Math.min(width, height + m.left - m.bottom + m.right) : width;
      const [x0, x1] = spec.x.domain, [y0, y1] = spec.y.domain;
      const fx = spec.x.log ? Math.log : (v) => v;
      const X = (v) => m.left + ((fx(v) - fx(x0)) / (fx(x1) - fx(x0))) * (right - m.left - m.right);
      const Y = (v) => height - m.bottom - ((v - y0) / (y1 - y0)) * (height - m.top - m.bottom);

      const s = svg("svg", { width: right, height, role: "img", "aria-label": spec.description });
      frame.insertBefore(s, tooltip);
      for (const t of spec.y.ticks) {
        svg("line", { x1: m.left, x2: right - m.right, y1: Y(t), y2: Y(t), class: "grid" }, s);
        svg("text", { x: m.left - 8, y: Y(t) + 4, class: "tick", "text-anchor": "end" }, s)
          .textContent = spec.y.format ? spec.y.format(t) : round(t);
      }
      for (const t of spec.x.ticks) {
        svg("text", { x: X(t), y: height - m.bottom + 18, class: "tick", "text-anchor": "middle" }, s)
          .textContent = spec.x.format ? spec.x.format(t) : thousands(t);
      }
      svg("line", { x1: m.left, x2: right - m.right, y1: Y(Math.max(0, y0)), y2: Y(Math.max(0, y0)),
        class: "axis" }, s);
      svg("text", { x: (m.left + right - m.right) / 2, y: height - 6, class: "axis-label",
        "text-anchor": "middle" }, s).textContent = spec.x.label;

      const line = (points, color, extra = {}) =>
        svg("path", { d: "M" + points.map(([x, y]) => `${X(x).toFixed(1)},${Y(y).toFixed(1)}`)
          .join("L"), fill: "none", stroke: color, "stroke-width": 2, "stroke-linejoin": "round",
          "stroke-linecap": "round", ...extra }, s);

      const marks = [];
      const base = Y(Math.max(0, y0));
      for (const r of spec.series) {
        if (r.kind === "bars") {
          for (const [a, b, y] of r.data) {
            const slot = X(b) - X(a), w = r.separate ? Math.min(24, slot - 4) : Math.max(1, slot - 2);
            const left = (X(a) + X(b) - w) / 2;
            const h = base - Y(y), c = Math.min(r.separate ? 4 : 1.5, h, w / 2);
            const d = `M${left},${base}V${base - h + c}q0,${-c} ${c},${-c}h${w - 2 * c}` +
              `q${c},0 ${c},${c}V${base}Z`;
            marks.push([a, b, svg("path", { d, fill: r.color, class: "mark" }, s)]);
          }
        }
      }
      for (const ref of spec.references ?? []) {
        svg("line", { x1: m.left, x2: right - m.right, y1: Y(ref.y), y2: Y(ref.y),
          class: "reference" }, s);
        svg("text", { x: right - m.right, y: Y(ref.y) + (ref.below ? 16 : -7), class: "reference-label",
          "text-anchor": "end" }, s).textContent = ref.name;
      }
      for (const r of spec.series) {
        if (r.kind === "line") line(r.data, r.color);
        if (r.kind === "steps") {
          const first = r.data[0], last = r.data[r.data.length - 1];
          const points = [[first[0], 0]];
          for (const [a, b, y] of r.data) points.push([a, y], [b, y]);
          points.push([last[1], 0]);
          line(points, r.color, { "stroke-linejoin": "miter" });
        }
        if (r.kind === "dots") {
          if (r.joined) line(r.data, r.color);
          for (const [x, y] of r.data)
            svg("circle", { cx: X(x), cy: Y(y), r: 4.5, fill: r.color, class: "dot" }, s);
        }
        if (r.kind === "points")
          for (const [x, y] of r.data)
            svg("circle", { cx: X(x), cy: Y(y), r: 2, fill: r.color, opacity: 0.55 }, s);
        if (r.kind === "paths")
          for (const p of r.data)
            line(p.map((y, i) => [i, y]), r.color, { "stroke-width": 1.25, opacity: 0.7 });
      }

      // The hover layer: a crosshair that snaps to the data, and one tooltip for all series.
      if (!spec.tooltip) return;
      const cross = svg("line", { y1: m.top, y2: height - m.bottom, class: "crosshair" }, s);
      cross.style.display = "none";
      const show = (event) => {
        const box = s.getBoundingClientRect();
        const px = Math.min(Math.max(event.clientX - box.left, m.left), right - m.right);
        const at = spec.snap.reduce((a, b) => (Math.abs(X(b) - px) < Math.abs(X(a) - px) ? b : a));
        cross.style.display = "";
        cross.setAttribute("x1", X(at));
        cross.setAttribute("x2", X(at));
        for (const [a, b, e] of marks) e.classList.toggle("active", a <= at && at < b);
        tooltip.replaceChildren();
        const { heading, rows } = spec.tooltip(at);
        html("div", "tooltip-heading", tooltip, heading);
        for (const [color, value, name] of rows) {
          const row = html("div", "tooltip-row", tooltip);
          html("span", "tooltip-key", row).style.background = color;
          html("strong", "", row, value);
          html("span", "", row, name);
        }
        tooltip.hidden = false;
        const w = tooltip.offsetWidth;
        tooltip.style.left = `${X(at) + 14 + w > width ? Math.max(0, X(at) - w - 14) : X(at) + 14}px`;
        tooltip.style.top = `${m.top}px`;
      };
      const hide = () => {
        cross.style.display = "none";
        tooltip.hidden = true;
        for (const [, , e] of marks) e.classList.remove("active");
      };
      s.addEventListener("pointermove", show);
      s.addEventListener("pointerdown", show);
      s.addEventListener("pointerleave", hide);
    };

    if (spec.table) {
      const details = html("details", "plot-data", root);
      html("summary", "", details, "Data");
      const wrapper = html("div", "table-wrapper", details);
      const table = html("table", "", wrapper);
      const head = html("tr", "", html("thead", "", table));
      for (const c of spec.table.columns) html("th", "", head, c);
      const body = html("tbody", "", table);
      for (const r of spec.table.rows) {
        const tr = html("tr", "", body);
        for (const c of r) html("td", "", tr, typeof c === "number" ? round(c, 4) : c);
      }
    }
    draw();
    let last = frame.clientWidth;
    new ResizeObserver(() => {
      if (frame.clientWidth !== last) { last = frame.clientWidth; draw(); }
    }).observe(frame);
  }

  // A histogram of a simulation, with the density that the theorem gives.
  function histogram(figure, h, density, spec) {
    const data = bins(h);
    const middle = data.map(([a, b]) => (a + b) / 2);
    const at = (x) => data.find(([a, b]) => a <= x && x < b);
    plot(figure, {
      series: [
        { name: "simulation", kind: "bars", color: SIMULATION, data },
        ...(density ? [{ name: spec.law, kind: "line", color: THEOREM,
          data: curve(density, h.lo, h.hi) }] : []),
      ],
      snap: middle,
      tooltip: (x) => {
        const [a, b, y] = at(x);
        return { heading: `${round(a, 2)} to ${round(b, 2)}`,
          rows: [[SIMULATION, round(y), "simulation"],
            ...(density ? [[THEOREM, round(density(x)), spec.law]] : [])] };
      },
      table: { columns: ["from", "to", "simulated density", ...(density ? [spec.law] : [])],
        rows: data.map(([a, b, y]) => [a, b, y, ...(density ? [density((a + b) / 2)] : [])]) },
      ...spec,
    });
  }

  const percent = (x) => `${round(100 * x, 1)}%`;
  const D = window.simulations;

  const charts = {
    fairCoin(figure) {
      const d = D.fairCoin;
      plot(figure, {
        description: "Frequency of heads against the bias of the coin, for one flip and for fairCoin.",
        x: { domain: [0, 1], ticks: [0, 0.25, 0.5, 0.75, 1], label: "bias p of the coin", format: round },
        y: { domain: [0, 1], ticks: [0, 0.25, 0.5, 0.75, 1], label: "frequency of heads" },
        series: [
          { name: "fairCoin", kind: "dots", joined: true, color: SIMULATION,
            data: d.p.map((p, i) => [p, d.fair[i]]) },
          { name: "one flip of the biased coin", kind: "dots", joined: true, color: OTHER,
            data: d.p.map((p, i) => [p, d.biased[i]]) },
        ],
        snap: d.p,
        tooltip: (p) => {
          const i = d.p.indexOf(p);
          return { heading: `p = ${p}`, rows: [[SIMULATION, percent(d.fair[i]), "heads with fairCoin"],
            [OTHER, percent(d.biased[i]), "heads with one flip"]] };
        },
        table: { columns: ["p", "fairCoin", "one flip"],
          rows: d.p.map((p, i) => [p, d.fair[i], d.biased[i]]) },
      });
    },

    rejection(figure) {
      const mass = 0.15865525393145707;
      histogram(figure, D.rejection.histogram, (x) => normal(x) / mass, {
        description: "Histogram of the accepted values, with the conditioned Gaussian density.",
        law: "density of the conditioned Gaussian",
        x: { domain: [1, 4], ticks: [1, 1.5, 2, 2.5, 3, 3.5, 4], label: "accepted value", format: round },
        y: { domain: [0, 1.6], ticks: [0, 0.4, 0.8, 1.2, 1.6], label: "density" },
      });
    },

    polar(figure) {
      histogram(figure, D.polar.histogram, (x) => normal(x), {
        description: "Histogram of the first output of the polar method, with the Gaussian density.",
        law: "density of 𝒩(0, 1)",
        x: { domain: [-4, 4], ticks: [-4, -2, 0, 2, 4], label: "first number returned" },
        y: { domain: [0, 0.45], ticks: [0, 0.1, 0.2, 0.3, 0.4], label: "density" },
      });
    },

    polarPoints(figure) {
      plot(figure, {
        description: "Pairs returned by the polar method, as points of the plane.",
        square: true,
        x: { domain: [-4, 4], ticks: [-4, -2, 0, 2, 4], label: "first number returned" },
        y: { domain: [-4, 4], ticks: [-4, -2, 0, 2, 4], label: "second number returned" },
        series: [{ kind: "points", color: SIMULATION,
          data: D.polar.points.filter(([x, y]) => Math.abs(x) < 4 && Math.abs(y) < 4) }],
      });
    },

    reservoir(figure) {
      const d = D.reservoir;
      plot(figure, {
        description: "Frequency of each element of a stream of ten elements.",
        height: 260,
        x: { domain: [0.5, 10.5], ticks: d.item, label: "position of the element in the stream" },
        y: { domain: [0, 0.12], ticks: [0, 0.04, 0.08, 0.12], format: percent, label: "frequency" },
        series: [{ name: "simulation", kind: "bars", color: SIMULATION, separate: true,
          data: d.item.map((i, k) => [i - 0.5, i + 0.5, d.frequency[k]]) }],
        references: [{ y: 0.1, name: "theorem: 1 / 10" }],
        snap: d.item,
        tooltip: (i) => ({ heading: `element ${i}`, rows: [
          [SIMULATION, percent(d.frequency[d.item.indexOf(i)]), "simulation"],
          ["var(--text-muted)", "10%", "theorem"]] }),
        table: { columns: ["element", "frequency"], rows: d.item.map((i, k) => [i, d.frequency[k]]) },
      });
    },

    ruin(figure) {
      const d = D.ruin;
      const exact = (p) => Math.min(1, ((1 - p) / p) ** d.a);
      plot(figure, {
        description: "Probability of ruin against the probability of winning a round.",
        x: { domain: [0.28, 0.92], ticks: [0.3, 0.4, 0.5, 0.6, 0.7, 0.8, 0.9],
          label: "probability p of winning a round", format: round },
        y: { domain: [0, 1.05], ticks: [0, 0.25, 0.5, 0.75, 1], label: "probability of ruin" },
        series: [
          { name: "theorem", kind: "line", color: THEOREM, data: curve(exact, 0.3, 0.9, 300) },
          { name: "simulation", kind: "dots", color: SIMULATION, data: d.p.map((p, i) => [p, d.ruined[i]]) },
        ],
        snap: d.p,
        tooltip: (p) => ({ heading: `p = ${p}`, rows: [
          [SIMULATION, percent(d.ruined[d.p.indexOf(p)]), "ruined in the simulation"],
          [THEOREM, percent(exact(p)), "theorem"]] }),
        table: { columns: ["p", "simulation", "theorem"],
          rows: d.p.map((p, i) => [p, d.ruined[i], exact(p)]) },
      });
    },

    ruinPaths(figure) {
      const ruined = D.ruin.paths.filter((p) => p[p.length - 1] === 0);
      const playing = D.ruin.paths.filter((p) => p[p.length - 1] !== 0);
      plot(figure, {
        description: "Number of coins of thirty gamblers over a hundred rounds.",
        x: { domain: [0, 100], ticks: [0, 20, 40, 60, 80, 100], label: "round" },
        y: { domain: [0, 40], ticks: [0, 10, 20, 30, 40], label: "coins" },
        series: [
          { name: `still playing (${playing.length})`, kind: "paths", color: SIMULATION, data: playing },
          { name: `ruined (${ruined.length})`, kind: "paths", color: OTHER, data: ruined },
        ],
      });
    },

    sequentialTest(figure) {
      const d = D.sequentialTest;
      plot(figure, {
        description: "Proportion of true null hypotheses rejected, against the number of data points.",
        x: { domain: [1, 1000], log: true, ticks: [1, 10, 100, 1000], label: "data points read so far" },
        y: { domain: [0, 0.5], ticks: [0, 0.1, 0.2, 0.3, 0.4, 0.5], format: percent,
          label: "proportion of false alarms" },
        series: [
          { name: "gaussianTest", kind: "line", color: SIMULATION, data: d.n.map((n, i) => [n, d.safe[i]]) },
          { name: "classical 5% test, repeated after each data point", kind: "line", color: OTHER,
            data: d.n.map((n, i) => [n, d.repeated[i]]) },
        ],
        references: [{ y: 0.05, name: "theorem: at most α = 5%" }],
        snap: d.n,
        tooltip: (n) => {
          const i = d.n.indexOf(n);
          return { heading: `after ${thousands(n)} data points`, rows: [
            [OTHER, percent(d.repeated[i]), "false alarms, repeated test"],
            [SIMULATION, percent(d.safe[i]), "false alarms, gaussianTest"]] };
        },
        table: { columns: ["data points", "gaussianTest", "repeated test"],
          rows: d.n.map((n, i) => [n, d.safe[i], d.repeated[i]]) },
      });
    },

    stoppingTime(figure) {
      histogram(figure, D.sequentialTest.stop, null, {
        description: "Histogram of the number of data points used when the null hypothesis is false.",
        height: 240,
        x: { domain: [0, 80], ticks: [0, 20, 40, 60, 80], label: "data points used before rejecting" },
        y: { domain: [0, 0.04], ticks: [0, 0.01, 0.02, 0.03, 0.04], label: "density" },
      });
    },

    metropolisHastings(figure) {
      histogram(figure, D.metropolisHastings.histogram,
        (x) => 0.3 * normal(x, -3) + 0.7 * normal(x, 3), {
          description: "Histogram of the states of the chain, with the target density.",
          law: "target density",
          x: { domain: [-7, 7], ticks: [-6, -3, 0, 3, 6], label: "state" },
          y: { domain: [0, 0.32], ticks: [0, 0.1, 0.2, 0.3], label: "density" },
        });
    },

    mhTraces(figure) {
      const trace = (title, data) => plot(figure, {
        title, height: 190, description: `States of the chain over a thousand steps, ${title}.`,
        x: { domain: [0, 1000], ticks: [0, 250, 500, 750, 1000], label: "step" },
        y: { domain: [-7, 7], ticks: [-6, -3, 0, 3, 6], label: "state" },
        series: [{ kind: "line", color: SIMULATION, data: data.map((y, i) => [i, y]) }],
        snap: data.map((_, i) => i),
        tooltip: (i) => ({ heading: `step ${i}`, rows: [[SIMULATION, round(data[i], 2), "state"]] }),
      });
      trace("proposal variance v = 0.05", D.metropolisHastings.small);
      trace("proposal variance v = 4", D.metropolisHastings.large);
    },

    gaussianMechanism(figure) {
      const d = D.gaussianMechanism;
      const a = bins(d.without), b = bins(d.with);
      plot(figure, {
        description: "Histograms of the released sum for two neighboring data sets.",
        x: { domain: [2, 19], ticks: [2, 6, 10, 14, 18], label: "released value" },
        y: { domain: [0, 0.22], ticks: [0, 0.05, 0.1, 0.15, 0.2], format: (t) => round(t, 2),
          label: "density" },
        series: [
          { name: "without the last person (sum 10)", kind: "steps", color: SIMULATION, data: a },
          { name: "with the last person (sum 11)", kind: "steps", color: OTHER, data: b },
        ],
        snap: a.map(([l, r]) => (l + r) / 2),
        tooltip: (x) => {
          const i = a.findIndex(([l, r]) => l <= x && x < r);
          return { heading: `${round(a[i][0], 2)} to ${round(a[i][1], 2)}`, rows: [
            [SIMULATION, round(a[i][2]), "without"], [OTHER, round(b[i][2]), "with"]] };
        },
        table: { columns: ["from", "to", "without", "with"],
          rows: a.map(([l, r, y], i) => [l, r, y, b[i][2]]) },
      });
    },

    epsilonGreedy(figure) {
      const d = D.epsilonGreedy;
      const panel = (epsilon, regret) => {
        const bound = (T) => (T * epsilon / d.K) * d.sumGaps;
        plot(figure, {
          title: `ε = ${epsilon}`, height: 240,
          description: `Average regret against the number of rounds, for epsilon = ${epsilon}.`,
          x: { domain: [0, 1000], ticks: [0, 250, 500, 750, 1000], label: "rounds T" },
          y: { domain: [0, 160], ticks: [0, 40, 80, 120, 160], label: "regret" },
          series: [
            { name: "simulated regret", kind: "dots", joined: true, color: SIMULATION,
              data: d.T.map((T, i) => [T, regret[i]]) },
            { name: "theorem: lower bound", kind: "line", color: THEOREM,
              data: d.T.map((T) => [T, bound(T)]) },
          ],
          snap: d.T,
          tooltip: (T) => ({ heading: `T = ${thousands(T)}`, rows: [
            [SIMULATION, round(regret[d.T.indexOf(T)], 1), "simulated regret"],
            [THEOREM, round(bound(T), 1), "lower bound"]] }),
          table: { columns: ["T", "simulated regret", "lower bound"],
            rows: d.T.map((T, i) => [T, regret[i], bound(T)]) },
        });
      };
      panel(0.1, d.low);
      panel(0.3, d.high);
    },
  };

  document.addEventListener("DOMContentLoaded", () => {
    // Mark the current page in the navigation.
    for (const link of document.querySelectorAll(".sidebar a"))
      if (link.pathname === location.pathname) {
        link.setAttribute("aria-current", "page");
        const list = link.closest("ul");
        list.scrollLeft = link.offsetLeft - list.offsetLeft - 16;
      }
    for (const figure of document.querySelectorAll("figure[data-chart]"))
      charts[figure.dataset.chart]?.(figure);
  });
})();
