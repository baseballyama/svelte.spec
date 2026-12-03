import { defineTest } from '#harness';

/** Parses CSS text into [property, value] pairs, normalizing insignificant white space. */
function decls(css) {
	return css
		.split(';')
		.map((s) => s.trim())
		.filter(Boolean)
		.map((s) => {
			const i = s.indexOf(':');
			const value = s
				.slice(i + 1)
				.trim()
				.replace(/\s+/g, ' ')
				.replace(/\s*,\s*/g, ', ')
				.replace(/\(\s+/g, '(')
				.replace(/\s+\)/g, ')');
			return [s.slice(0, i).trim(), value];
		});
}

function path(style = 'stroke-linecap: butt', length = 100) {
	const svg = document.createElementNS('http://www.w3.org/2000/svg', 'svg');
	const node = document.createElementNS('http://www.w3.org/2000/svg', 'path');
	node.setAttribute('style', style);
	// jsdom has no SVG geometry: stub getTotalLength
	node.getTotalLength = () => length;
	svg.append(node);
	document.body.append(svg);
	return node;
}

export default defineTest({
	spec: ["lib.transition.draw.length","lib.transition.computed-at-call"],
	description: "draw adds the integer part of the stroke width to getTotalLength() unless stroke-linecap is butt, reading the computed styles when draw is called (client only: the functions read computed styles of DOM elements)",
	kind: "runtime",
	modes: ["client"],
	test({ module, assert }) {
		assert.equal(decls(module.draw(path('stroke-linecap: butt; stroke-width: 3.7px')).css(0, 1))[0][1], '100');
		assert.equal(decls(module.draw(path('stroke-linecap: round; stroke-width: 3.7px')).css(0, 1))[0][1], '103');
		assert.equal(decls(module.draw(path('stroke-linecap: square; stroke-width: 10px')).css(0, 1))[0][1], '110');
		// the computed styles are read when draw is called: changing them afterwards changes neither css nor duration
		const node = path('stroke-linecap: round; stroke-width: 10px');
		const config = module.draw(node, { speed: 2 });
		const before = config.css(0.5, 0.5);
		assert.equal(config.duration, 55);
		node.setAttribute('style', 'stroke-linecap: butt; stroke-width: 30px');
		assert.equal(config.css(0.5, 0.5), before);
		assert.equal(config.duration, 55);
		assert.equal(decls(before)[0][1], '110');
	},
});
