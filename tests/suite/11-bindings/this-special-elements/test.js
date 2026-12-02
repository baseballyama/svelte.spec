import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.this.element', 'bind.target.general'],
	description: 'bind:this on svelte:window, svelte:document and svelte:body assigns the window, the document and document.body; nothing is rendered on the server',
	kind: 'runtime',
	html: '<output>true true true</output>',
	ssrHtml: '<output>pending</output>'
});
