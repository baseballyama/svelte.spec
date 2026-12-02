import { defineTest } from '#harness';

const SVG = 'http://www.w3.org/2000/svg';
const HTML = 'http://www.w3.org/1999/xhtml';

export default defineTest({
	spec: ['svelte-element.ns.xmlns', 'svelte-element.ns.svg-parent', 'svelte-element.ns.foreign-object'],
	description: 'A svelte:element inside an SVG svelte:element, inside an each block in svg, or inside a block in a foreignObject gets the namespace of its static parent (client only: the HTML parser ignores the dynamic parent)',
	kind: 'runtime',
	modes: ['client'],
	test({ target, assert }) {
		const [svg1, svg2] = target.querySelectorAll('svg');
		const [p1, p2] = target.querySelectorAll('path');
		assert.equal(svg1.namespaceURI, SVG);
		assert.equal(svg2.namespaceURI, SVG);
		assert.equal(p1.namespaceURI, SVG);
		assert.equal(p2.namespaceURI, SVG);
		assert.equal(p2.getAttribute('d'), 'M0 0');
		assert.equal(target.querySelector('g').namespaceURI, SVG);
		assert.equal(target.querySelector('span').namespaceURI, HTML);
	}
});
