import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.svelte-self.render', 'legacy.svelte-self.early.placement'],
	description: 'svelte:self may be placed in an each block',
	kind: 'runtime',
	html: '<li>root<ul><li>a<ul></ul></li><li>b<ul><li>c<ul></ul></li></ul></li></ul></li>'
});
