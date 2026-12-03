import { defineTest } from '#harness';
import { clientDecls, serverDecls, stripClient, stripServer } from '../_lib/wrapper.js';

export default defineTest({
	spec: ["css.custom-property.svg", "css.custom-property.server"],
	description: "A component at the top level of a template whose other elements are SVG elements is in an SVG position, so its wrapper is a g element (no hydrate mode: the HTML parser puts a g element outside svg in the HTML namespace, so the server output cannot be hydrated into the SVG element the client creates; the wrapper's style attribute is not compared verbatim: its white space is implementation-defined)",
	kind: 'runtime',
	modes: ['client', 'server'],

	test({ target, assert }) {
		assert.htmlEqual(stripClient(target), '<svg><g><p>x</p></g></svg><g><p>x</p></g>');
		const [inner, outer] = target.querySelectorAll('g');
		assert.deepEqual(clientDecls(inner), ['--x: 1']);
		assert.deepEqual(clientDecls(outer), ['--y: 2']);
		assert.equal(outer.namespaceURI, 'http://www.w3.org/2000/svg');
	},

	testServer({ html, assert }) {
		assert.deepEqual(serverDecls(html), [['--x: 1'], ['--y: 2']]);
		assert.htmlEqual(stripServer(html), '<svg><g><p>x</p></g></svg><g><p>x</p></g>');
	}
});
