import { defineTest } from '#harness';

export default defineTest({
	spec: ['ns.root-inferred', 'ns.foreign-object'],
	description: 'A snippet body declared inside an svg element whose elements are HTML elements is in the HTML namespace (snippet bodies are inferred like a root fragment)',
	kind: 'runtime',
	modes: ["client", "hydrate"],
	test: ({ target, assert }) => {
		const ns = (el) => el.localName + ':' + ({ 'http://www.w3.org/1999/xhtml': 'html', 'http://www.w3.org/2000/svg': 'svg', 'http://www.w3.org/1998/Math/MathML': 'mathml' })[el.namespaceURI];
		assert.deepEqual([...target.querySelectorAll('*')].map(ns), ["svg:svg", "foreignObject:svg", "p:html"]);
	}
});
