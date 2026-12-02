import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.focused', 'bind.target.general'],
	description: 'bind:focused on svelte:window and svelte:document assigns false, since neither is ever the active element; nothing is rendered on the server',
	kind: 'runtime',
	html: '<output>false false</output>',
	ssrHtml: '<output>x y</output>'
});
