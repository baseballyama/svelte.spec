import { defineTest } from '#harness';

export default defineTest({
	spec: ["event.delegate.native-stop"],
	description: "A native listener that stops propagation below the root prevents delegated handlers",
	kind: 'runtime',
	compileOptions: { runes: true },
	modes: ['client', 'hydrate'],
	test({ target, assert, logs }) {
		target.querySelector('button').click();
		assert.deepEqual(logs, []);
	}
});
