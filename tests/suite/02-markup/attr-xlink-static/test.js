import { defineTest } from '#harness';

export default defineTest({
	spec: ['attr.runtime.xlink', 'attr.runtime.static'],
	description: 'A static xlink:href is in the XLink namespace on an SVG element, where the HTML parser puts it, and in no namespace on an HTML element',
	kind: 'runtime',
	html: '<svg><use xlink:href="#a"></use></svg><p xlink:href="#a"></p>',
	test({ target, assert }) {
		const ns = 'http://www.w3.org/1999/xlink';
		assert.equal(target.querySelector('use').getAttributeNS(ns, 'href'), '#a');
		assert.equal(target.querySelector('p').getAttributeNS(ns, 'href'), null);
		assert.equal(target.querySelector('p').getAttribute('xlink:href'), '#a');
	}
});
