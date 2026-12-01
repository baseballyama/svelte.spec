import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.abort.rerun', 'async.abort.fork-speculative', 'async.abort.fork-discard', 'async.abort.fork-commit'],
	description: 'Evaluating a reaction again in a fork does not abort the signal of its current evaluation; discarding the fork aborts the signal of the fork\'s evaluation; committing the fork aborts the signal of the evaluation it replaces (client only: forks do not exist on the server)',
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
		assert.htmlEqual(output.innerHTML, '2');
		assert.deepEqual(logs.splice(0), ['aborted 1', 'started 2']);

		fork.click();
		await tick();
		assert.htmlEqual(output.innerHTML, '2');
		assert.deepEqual(logs.splice(0), ['started 3']);

		commit.click();
		await tick();
		assert.htmlEqual(output.innerHTML, '3');
		assert.deepEqual(logs.splice(0), ['aborted 2']);
	}
});
