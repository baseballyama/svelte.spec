import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.snapshot.plain-tojson"],
	description: "toJSON of a plain object is not called; it is copied as a property (production mode: the function is uncloneable)",
	kind: 'runtime',

	test({ module, assert }) {
		assert.deepEqual(module.run(), ['a,toJSON', true]);
	},

	testServer({ module, assert }) {
		assert.deepEqual(module.run(), ['a,toJSON', true]);
	}
});
