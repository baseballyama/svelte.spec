import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.abort.rerun', 'async.abort.fork-speculative', 'async.abort.fork-discard', 'async.abort.fork-commit'],
	description: 'For the condition of an if block, a rerun aborts the previous signal; an evaluation in a fork does not, until the fork is committed; discarding the fork aborts the signal of its own evaluation (client only)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { async: true } },

	async test({ assert, target, tick, logs }) {
		const [increment, fork, commit, discard] = target.querySelectorAll('button');
		const [output] = target.querySelectorAll('output');
		await tick();
		assert.htmlEqual(output.innerHTML, '0');
		assert.deepEqual(logs.splice(0), ['started 0']);

		increment.click();
		await tick();
		assert.htmlEqual(output.innerHTML, '1');
		assert.deepEqual(logs.splice(0), ['aborted 0', 'started 1']);

		fork.click();
		await tick();
		assert.htmlEqual(output.innerHTML, '1');
		assert.deepEqual(logs.splice(0), ['started 2']);

		discard.click();
		await tick();
		assert.htmlEqual(output.innerHTML, '1');
		assert.deepEqual(logs.splice(0), ['aborted 2']);

		increment.click();
		await tick();
		assert.deepEqual(logs.splice(0), ['aborted 1', 'started 2']);

		fork.click();
		await tick();
		assert.deepEqual(logs.splice(0), ['started 3']);

		commit.click();
		await tick();
		assert.htmlEqual(output.innerHTML, '3');
		assert.deepEqual(logs.splice(0), ['aborted 2']);
	}
});
