import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.snapshot.map-set-detection"],
	description: "An object that inherits from Map.prototype but is not a Map is copied with new Map(value), which throws a TypeError",
	kind: 'runtime',

	test({ module, assert }) {
		assert.equal(module.run(), 'TypeError');
	},
	testServer({ module, assert }) {
		assert.equal(module.run(), 'TypeError');
	}
});
