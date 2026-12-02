import { defineTest } from '#harness';

export default defineTest({
	spec: ['store.sub.invalid-shape'],
	description: 'In development mode, a store subscription whose value has a subscribe property that is not callable throws store_invalid_shape. Hydrate mode is omitted because the server render throws first',
	kind: 'runtime',
	modes: ['client', 'server'],
	compileOptions: { dev: true },
	runtimeError: 'store_invalid_shape'
});
