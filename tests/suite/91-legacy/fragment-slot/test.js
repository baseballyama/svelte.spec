import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.fragment.slot'],
	description: 'svelte:fragment passes its content, without a wrapper element, to the named slot',
	kind: 'runtime',
	html: '<div>1<span>2</span></div>'
});
