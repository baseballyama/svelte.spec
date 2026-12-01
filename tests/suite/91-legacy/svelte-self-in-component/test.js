import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.svelte-self.early.placement'],
	description: 'svelte:self may be placed in the content of a component',
	kind: 'runtime',
	html: '<b>0</b><div><b>1</b></div>'
});
