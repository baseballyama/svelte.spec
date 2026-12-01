import { defineTest } from '#harness';

export default defineTest({
	spec: ["effect.root","effect.root.destroy"],
	description: "$effect.root runs its function synchronously; nested effects run at the next flush; the returned function destroys the nested effects and then calls the teardown returned by the function",
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ assert, target, logs, flushSync }) {
		const [inc, stopButton] = target.querySelectorAll('button');
		assert.deepEqual(logs, ['before', 'root', 'after', 'inner 0']);
		stopButton.click();
		assert.deepEqual(logs, ['before', 'root', 'after', 'inner 0', 'inner teardown', 'root teardown']);
		inc.click();
		flushSync();
		assert.deepEqual(logs, ['before', 'root', 'after', 'inner 0', 'inner teardown', 'root teardown']);
	},
	testServer({ assert, logs }) {
		assert.deepEqual(logs, ['before', 'after']);
	}
});
