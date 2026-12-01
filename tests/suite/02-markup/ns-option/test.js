import { defineTest } from '#harness';

export default defineTest({
	spec: ["ns.option"],
	description: "The namespace option applies when the fragment contains no element that decides it",
	kind: "runtime",
	modes: ["client","hydrate"],
	test: ({ target, assert }) => {
		const ns = (el) => el.localName + ':' + ({ 'http://www.w3.org/1999/xhtml': 'html', 'http://www.w3.org/2000/svg': 'svg', 'http://www.w3.org/1998/Math/MathML': 'mathml' })[el.namespaceURI];
		assert.deepEqual([...target.querySelectorAll('*')].map(ns), ["svg:svg","g:svg"]);
	}
});
