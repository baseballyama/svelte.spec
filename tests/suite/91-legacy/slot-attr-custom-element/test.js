import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.slot-attr.early.placement'],
	description: 'A slot attribute anywhere inside a custom element (or svelte:element) is an ordinary attribute',
	kind: 'ssr',
	html: '<my-element><div><span slot="a">x</span></div></my-element>'
});
