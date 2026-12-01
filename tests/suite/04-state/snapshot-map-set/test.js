import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.snapshot.map-set"],
	description: "Maps and Sets are copied shallowly: their values are not snapshotted (client only: on the server the value is not a proxy, so the shallow copy cannot be told apart)",
	kind: 'runtime',
	modes: ['client'],

	test({ module, assert }) {
		assert.deepEqual(module.run(), [true, true, true, true, true, true]);
	}
});
