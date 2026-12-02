import { defineTest } from '#harness';

export default defineTest({
	spec: ['store.sub.invalid-shape'],
	description: 'In development mode, a store subscription whose value is a number (here 0, a falsy value that is not nullish) throws store_invalid_shape. Hydrate mode is omitted because the server render throws first',
	kind: 'runtime',
	modes: ['client', 'server'],
	compileOptions: { dev: true },
	props: { count: 0 },
	runtimeError: 'store_invalid_shape'
});
