import { defineTest } from '#harness';

export default defineTest({
	spec: ['markup.element.lowercase'],
	description: 'SVG tag names written as in the HTML table of adjusted SVG tag names keep their case (foreignObject, linearGradient, textPath), and lowercase MathML names (including one with a hyphen) are kept as written, on the client, in server output and after hydration',
	kind: 'runtime',
	html: '<svg><foreignObject></foreignObject><linearGradient id="g"></linearGradient><textPath></textPath></svg><math><mi>x</mi><annotation-xml></annotation-xml></math>',
	test: ({ target, assert }) => {
		const svg = /** @type {SVGSVGElement} */ (target.querySelector('svg'));
		assert.deepEqual([...svg.children].map((e) => e.localName), ['foreignObject', 'linearGradient', 'textPath']);
		const math = /** @type {Element} */ (target.querySelector('math'));
		assert.deepEqual([...math.children].map((e) => e.localName), ['mi', 'annotation-xml']);
	}
});
