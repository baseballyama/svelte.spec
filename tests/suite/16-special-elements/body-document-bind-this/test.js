import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-body.bind-this', 'svelte-document.bind-this'],
	description: 'bind:this on svelte:body binds document.body; on svelte:document it binds document',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	html: '<output>true true</output>'
});
