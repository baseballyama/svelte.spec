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
	spec: ["lib.transition.draw.css"],
	description: "draw css: stroke-dasharray len and stroke-dashoffset u * len (client only: the functions read computed styles of DOM elements)",
	kind: "runtime",
	modes: ["client"],
	test({ module, assert }) {
		const config = module.draw(path('stroke-linecap: butt', 80));
		assert.deepEqual(decls(config.css(0.75, 0.25)), [
			['stroke-dasharray', '80'],
			['stroke-dashoffset', '20']
		]);
		assert.deepEqual(decls(config.css(1, 0)), [
			['stroke-dasharray', '80'],
			['stroke-dashoffset', '0']
		]);
	},
});
