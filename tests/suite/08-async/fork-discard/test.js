import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.fork.discard', 'async.fork.commit-discarded'],
	description: 'A discarded fork never applies its changes, and committing it afterwards rejects with fork_discarded (client only)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { async: true } },

	async test({ assert, target, tick, logs }) {
		await tick();
		const [fork, discard, commit, add] = target.querySelectorAll('button');
		const p = () => target.querySelector('p')?.innerHTML;

		fork.click();
		await tick();
		discard.click();
		await tick();
		assert.equal(p(), '0 0');

		add.click();
		await tick();
		assert.equal(p(), '10 10');

		commit.click();
		await tick();
		assert.equal(p(), '10 10');
		assert.deepEqual(logs, ['load 0', 'load 1', 'load 10', 'rejected true']);
	}
});
