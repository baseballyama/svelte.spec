import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.svelte-self.early.placement', 'legacy.svelte-self.render'],
	description: 'svelte:self in the else branch of an if block is accepted and renders the component recursively',
	kind: 'runtime',
	html: '<span>0</span><span>1</span><span>2</span><b>end</b>'
});
