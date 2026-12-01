import { defineTest } from '#harness';

export default defineTest({
	spec: ["ns.svg-a-children"],
	description: 'An a element directly in a snippet is classified by its SVG children even inside an HTML div (client only: hydration adopts the elements the HTML parser creates)',
	kind: 'runtime',
	modes: ['client'],
	test: ({ target, assert }) => {
		const ns = (el) => el.localName + ':' + ({ 'http://www.w3.org/1999/xhtml': 'html', 'http://www.w3.org/2000/svg': 'svg', 'http://www.w3.org/1998/Math/MathML': 'mathml' })[el.namespaceURI];
		assert.deepEqual([...target.querySelectorAll('*')].map(ns), ["div:html", "a:svg", "rect:svg"]);
	}
});
