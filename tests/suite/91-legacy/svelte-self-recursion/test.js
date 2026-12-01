import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.svelte-self.render'],
	description: 'svelte:self instantiates the component that contains it',
	kind: 'runtime',
	html: '<span>0</span><span>1</span><span>2</span>'
});
