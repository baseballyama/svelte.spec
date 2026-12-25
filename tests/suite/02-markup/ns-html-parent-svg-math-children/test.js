import { defineTest } from '#harness';

export default defineTest({
	spec: ['ns.children-html', 'ns.foreign-object', 'ns.svg-root-element'],
	description: 'In the content of an HTML element or of foreignObject, svg and math elements get their own namespaces and other elements the HTML namespace',
	kind: 'runtime',

	test({ target, assert }) {
		const names = (parent) => [...parent.children].map((e) => e.namespaceURI.split('/').pop());
		const expected = ['svg', 'MathML', 'xhtml'];
		assert.deepEqual(names(target.querySelector('div')), expected);
		assert.deepEqual(names(target.querySelector('foreignObject')), expected);
	}
});
