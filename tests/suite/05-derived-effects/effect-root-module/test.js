import { defineTest } from '#harness';

export default defineTest({
	spec: ["effect.root","effect.server"],
	description: "$effect.root works in a .svelte.js module outside any component; on the server its function is not called",
	kind: 'runtime',
	test({ module, assert, flushSync, logs }) {
		const counter = new module.Counter();
		const stop = module.watch(counter);
		assert.deepEqual(logs, ['root']);
		flushSync();
		counter.count++;
		flushSync();
		stop();
		counter.count++;
		flushSync();
		assert.deepEqual(logs, ['root', 'double 0', 'double 2']);
	},
	testServer({ module, assert, logs }) {
		const counter = new module.Counter();
		const stop = module.watch(counter);
		assert.equal(typeof stop, 'function');
		stop();
		assert.deepEqual(logs, []);
	}
});
