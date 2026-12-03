import { defineTest } from '#harness';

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
	spec: ["lib.transition.draw.duration"],
	description: "draw duration: len / speed, duration(len), or duration as given (which takes precedence over speed) (client only: the functions read computed styles of DOM elements)",
	kind: "runtime",
	modes: ["client"],
	test({ module, assert }) {
		assert.equal(module.draw(path(), { speed: 2 }).duration, 50);
		const lengths = [];
		assert.equal(module.draw(path(), { duration: (len) => (lengths.push(len), len * 3) }).duration, 300);
		assert.deepEqual(lengths, [100]);
		assert.equal(module.draw(path(), { duration: 123, speed: 2 }).duration, 123);
		assert.equal(module.draw(path(), { duration: (len) => len + 1, speed: 2 }).duration, 101);
	},
});
