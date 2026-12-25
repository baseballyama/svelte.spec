import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.abort.fork-commit', 'async.abort.fork-speculative'],
	description: 'When a fork is committed while its async work is pending, the signal of the evaluation that it replaces is aborted at the latest when the batch of the fork is committed; before the call of commit() it is not aborted (client only: forks do not exist on the server)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { async: true } },
	async test({ instance, target, assert, flushSync, logs, tick }) {
		const wait = async () => {
			flushSync();
			await tick();
			await tick();
		};
		instance.settle(0);
		await wait();
		assert.htmlEqual(target.innerHTML, '<p>0 0</p>');

		const fork = instance.start_fork(1);
		await wait();
		assert.deepEqual(logs, ['load 0', 'load 1']);

		let resolved = false;
		fork.commit().then(() => (resolved = true));
		await wait();
		assert.htmlEqual(target.innerHTML, '<p>0 0</p>');
		assert.equal(resolved, false);

		instance.settle(1);
		await wait();
		assert.htmlEqual(target.innerHTML, '<p>1 1</p>');
		assert.deepEqual(logs, ['load 0', 'load 1', 'aborted 0']);
		assert.equal(resolved, true);
	}
});
