import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.let.children-invalid'],
	description: 'When the parent uses let: on a svelte:fragment of the default slot of a component, the children prop throws invalid_default_snippet when rendered',
	kind: 'runtime',
	modes: ['client', 'server'],
	runtimeError: 'invalid_default_snippet'
});
