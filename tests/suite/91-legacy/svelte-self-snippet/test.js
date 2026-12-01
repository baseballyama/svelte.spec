import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.svelte-self.early.placement'],
	description: 'svelte:self may be placed in a snippet block',
	kind: 'runtime',
	html: '<b>0</b><b>1</b>'
});
