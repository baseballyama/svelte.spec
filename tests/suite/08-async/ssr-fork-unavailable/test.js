import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.fork.server'],
	description: 'fork() is not available during server rendering and throws lifecycle_function_unavailable',
	kind: 'ssr',
	compileOptions: { experimental: { async: true } },
	runtimeError: 'lifecycle_function_unavailable'
});
