import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.svelte-component.early.invalid-this', 'legacy.svelte-component.render'],
	description: 'A quoted this value consisting of a single expression tag is accepted',
	kind: 'runtime',
	html: '<p>A</p>'
});
