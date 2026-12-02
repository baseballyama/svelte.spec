import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.slot-attr.early.placement'],
	description: 'A slot attribute inside svelte:element or a custom element is an ordinary attribute',
	kind: 'runtime',
	html: '<div><p slot="x">a</p></div><my-element><p slot="y">b</p></my-element>'
});
