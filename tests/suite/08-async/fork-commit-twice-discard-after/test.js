import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.fork.commit-again', 'async.fork.discard-after-commit', 'async.fork.speculative'],
	description: 'A fork without async work still does not apply its changes until committed; committing again resolves without re-applying, and discard() after commit() has no effect (client only)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { async: true } },

	async test({ assert, target, tick, logs }) {
		const [fork, commit, discard] = target.querySelectorAll('button');
		const p = () => target.querySelector('p').innerHTML;

		fork.click();
		await tick();
		assert.equal(p(), '0');

		commit.click();
		await tick();
		assert.equal(p(), '1');

		commit.click();
		discard.click();
		await tick();
		assert.equal(p(), '1');
		assert.deepEqual(logs, ['committed 1', 'committed 1']);
	}
});
