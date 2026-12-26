import { defineTest } from '#harness';

const SVG = 'http://www.w3.org/2000/svg';
const HTML = 'http://www.w3.org/1999/xhtml';

export default defineTest({
	spec: ['svelte-element.ns.svg-parent', 'svelte-element.ns.svg-tag', 'svelte-element.ns.option'],
	description: 'The namespace of a svelte:element in a svelte:element follows the static namespace of the outer one, not its runtime tag, and in the content of a component the namespace option (client only: in the other modes the HTML parser creates the elements)',
	kind: 'runtime',
	modes: ['client'],

	test({ target, assert }) {
		const [a, b, c] = target.children;
		assert.equal(a.namespaceURI, SVG);
		assert.equal(a.children[0].namespaceURI, HTML);
		assert.equal(b.namespaceURI, SVG);
		assert.equal(b.children[0].namespaceURI, SVG);
		assert.equal(c.children[0].namespaceURI, HTML);
	}
});
