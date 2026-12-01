import { defineTest } from '#harness';

export default defineTest({
	spec: ["style.shorthand"],
	description: "A shorthand style: directive whose name is a store subscription reads the store (client mode only: server rendering of this construct is tested by style-shorthand-store-server)",
	kind: 'runtime',
	modes: ['client'],
	test({ assert, logs }) {
		assert.deepEqual(logs, ['subscribe']);
	}
});
