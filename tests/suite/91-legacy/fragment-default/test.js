import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.fragment.default'],
	description: 'svelte:fragment without a slot attribute is default slot content; its let: directives receive the default slot props',
	kind: 'runtime',
	html: '<div>[x]</div>'
});
