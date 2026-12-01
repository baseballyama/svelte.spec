import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.svelte-component.falsy'],
	description: 'svelte:component with a null value renders nothing on the server',
	kind: 'runtime',
	html: '<p>after</p>'
});
