import { defineTest } from '#harness';

export default defineTest({
	spec: ["store.sub.script-read","store.sub.value","store.sub.assign"],
	description: "Reads in the instance script see the store value at the time of the read",
	kind: 'runtime',
	html: "<p>2</p>",

	test({ assert, logs }) {
		assert.deepEqual(logs, [0, 1, 2]);
	},

	testServer({ assert, logs }) {
		assert.deepEqual(logs, [0, 1, 2]);
	}
});
