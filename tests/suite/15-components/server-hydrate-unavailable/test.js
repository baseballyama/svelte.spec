import { defineTest } from '#harness';

export default defineTest({
	spec: ['component.mount.server'],
	description: 'Calling hydrate during server rendering throws lifecycle_function_unavailable',
	kind: 'ssr',
	runtimeError: 'lifecycle_function_unavailable'
});
