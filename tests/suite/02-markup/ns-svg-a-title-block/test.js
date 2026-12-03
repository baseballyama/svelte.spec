import { defineTest } from '#harness';

export default defineTest({
	spec: ['ns.svg-a-title', 'ns.root-inferred'],
	description: 'a and title in block branches inside an svg element are SVG elements (the walk to the enclosing element passes through blocks)',
	kind: 'runtime',
	modes: ["client", "hydrate"],
	test: ({ target, assert }) => {
		const ns = (el) => el.localName + ':' + ({ 'http://www.w3.org/1999/xhtml': 'html', 'http://www.w3.org/2000/svg': 'svg', 'http://www.w3.org/1998/Math/MathML': 'mathml' })[el.namespaceURI];
		assert.deepEqual([...target.querySelectorAll('*')].map(ns), ["svg:svg", "a:svg", "text:svg", "title:svg"]);
	}
});
