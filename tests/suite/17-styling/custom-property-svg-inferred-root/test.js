import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.custom-property.svg", "css.custom-property.server"],
	description: "A component at the top level of a template whose other elements are SVG elements is in an SVG position, so its wrapper is a g element (no hydrate mode: the HTML parser puts a g element outside svg in the HTML namespace, so the server output cannot be hydrated into the SVG element the client creates)",
	kind: 'runtime',
	modes: ['client', 'server'],
	html: '<svg><g style="--x: 1;"><p>x</p></g></svg><g style="--y: 2;"><p>x</p></g>',

	test({ target, assert }) {
		const [inner, outer] = target.querySelectorAll('g');
		assert.equal(inner.style.getPropertyValue('--x'), '1');
		assert.equal(outer.style.getPropertyValue('--y'), '2');
		assert.equal(outer.namespaceURI, 'http://www.w3.org/2000/svg');
	}
});
