import { defineTest } from '#harness';
import { clientDecls, serverDecls, stripClient, stripServer } from '../_lib/wrapper.js';

export default defineTest({
	spec: ["css.custom-property.svg","css.custom-property.server"],
	description: "In SVG the wrapper is a g element (the wrapper's style attribute is not compared verbatim: its white space is implementation-defined)",
	kind: 'runtime',

	test({ target, assert }) {
		assert.htmlEqual(stripClient(target), '<svg><g><rect width="1" height="1"></rect></g></svg>');
		const g = /** @type {SVGGElement} */ (target.querySelector('g'));
		assert.equal(g.namespaceURI, 'http://www.w3.org/2000/svg');
		assert.deepEqual(clientDecls(g), ['--fill: red']);
		assert.equal(g.style.display, '');
		assert.deepEqual(g.getAttributeNames(), ['style']);
	},

	testServer({ html, assert }) {
		assert.deepEqual(serverDecls(html), [['--fill: red']]);
		assert.htmlEqual(stripServer(html), '<svg><g><rect width="1" height="1"></rect></g></svg>');
	}
});
