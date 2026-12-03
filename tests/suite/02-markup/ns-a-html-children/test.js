import { defineTest } from '#harness';

export default defineTest({
	spec: ['ns.svg-a-children', 'ns.root-inferred', 'ns.children-html'],
	description: 'An a element whose children are HTML elements, or only an svg element, is an HTML element, at the top level, in a snippet and in the children of a component',
	kind: 'runtime',
	modes: ["client", "hydrate"],
	test: ({ target, assert }) => {
		const ns = (el) => el.localName + ':' + ({ 'http://www.w3.org/1999/xhtml': 'html', 'http://www.w3.org/2000/svg': 'svg', 'http://www.w3.org/1998/Math/MathML': 'mathml' })[el.namespaceURI];
		assert.deepEqual([...target.querySelectorAll('*')].map(ns), ["div:html", "a:html", "span:html", "div:html", "a:html", "span:html", "div:html", "a:html", "span:html", "a:html", "svg:svg"]);
	}
});
