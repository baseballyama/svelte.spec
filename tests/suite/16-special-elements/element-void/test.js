import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-element.void'],
	description: 'The content of a void svelte:element is not serialized',
	kind: 'runtime',
	html: '<br><hr>'
});
