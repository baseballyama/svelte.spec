import { defineTest } from '#harness';

export default defineTest({
	spec: ['ns.root-inferred', 'ns.mathml-names'],
	description: 'The root fragment of a component whose regular elements are all MathML elements is in the MathML namespace, including its block branches',
	kind: 'runtime',
	modes: ["client", "hydrate"],
	test: ({ target, assert }) => {
		const ns = (el) => el.localName + ':' + ({ 'http://www.w3.org/1999/xhtml': 'html', 'http://www.w3.org/2000/svg': 'svg', 'http://www.w3.org/1998/Math/MathML': 'mathml' })[el.namespaceURI];
		assert.deepEqual([...target.querySelectorAll('*')].map(ns), ["math:mathml", "mrow:mathml", "mrow:mathml", "mrow:mathml", "mrow:mathml"]);
	}
});
