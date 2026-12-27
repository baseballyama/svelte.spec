import { defineTest } from '#harness';

const ns = (el) => el.localName + ':' + ({ 'http://www.w3.org/1999/xhtml': 'html', 'http://www.w3.org/2000/svg': 'svg', 'http://www.w3.org/1998/Math/MathML': 'mathml' })[el.namespaceURI];
const all = (root) => [...root.querySelectorAll('*')].map(ns);

export default defineTest({
	spec: ['ns.nested-foreign', 'ns.children-svg', 'ns.children-mathml', 'options.fragments'],
	description: 'With the compile option fragments: "tree", math inside svg is an SVG element and svg inside math a MathML element, as with "html" (expected failure on the client: the reference gives them their own namespace)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	compileOptions: { fragments: 'tree' },
	test: ({ target, assert }) => {
		assert.deepEqual(all(target), ['svg:svg', 'math:svg', 'mi:svg', 'math:mathml', 'svg:mathml', 'rect:mathml']);
	}
});
