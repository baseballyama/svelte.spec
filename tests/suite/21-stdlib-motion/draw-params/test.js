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
	spec: ["lib.transition.draw.config","lib.transition.draw.duration"],
	description: "draw passes delay and easing through; a speed with a zero length gives a duration of 0; a numeric duration of 0 is used as given (client only: the functions read computed styles of DOM elements)",
	kind: "runtime",
	modes: ["client"],
	test({ module, assert }) {
		const easing = (x) => x * x;
		const config = module.draw(path(), { delay: 25, easing });
		assert.equal(config.delay, 25);
		assert.equal(config.easing, easing);
		assert.equal(config.duration, 800);
		assert.equal(module.draw(path('stroke-linecap: butt', 0), { speed: 3 }).duration, 0);
		assert.equal(module.draw(path(), { duration: 0, speed: 3 }).duration, 0);
		assert.deepEqual(decls(module.draw(path('stroke-linecap: butt', 0)).css(0.5, 0.5)), [
			['stroke-dasharray', '0'],
			['stroke-dashoffset', '0']
		]);
	},
});
