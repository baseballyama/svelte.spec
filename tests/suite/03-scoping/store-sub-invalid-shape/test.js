import { defineTest } from '#harness';

export default defineTest({
	spec: ["store.sub.invalid-shape"],
	description: "In development mode, subscribing to a value without a subscribe method throws store_invalid_shape. Hydrate mode is omitted because the server render throws first",
	kind: 'runtime',
	modes: ["client","server"],
	compileOptions: {dev: true},
	runtimeError: "store_invalid_shape"
});
