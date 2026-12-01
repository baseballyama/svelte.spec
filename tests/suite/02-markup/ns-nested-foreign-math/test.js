import { defineTest } from '#harness';

export default defineTest({
	spec: ["ns.nested-foreign"],
	description: 'svg inside math is a MathML element, as the HTML parser does',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test: ({ target, assert }) => {
		const ns = (el) => el.localName + ':' + ({ 'http://www.w3.org/1999/xhtml': 'html', 'http://www.w3.org/2000/svg': 'svg', 'http://www.w3.org/1998/Math/MathML': 'mathml' })[el.namespaceURI];
		assert.deepEqual([...target.querySelectorAll('*')].map(ns), ["math:mathml", "svg:mathml", "rect:mathml"]);
	}
});
