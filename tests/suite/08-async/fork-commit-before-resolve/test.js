import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.fork.commit', 'async.fork.commit-promise'],
	description: 'Committing a fork whose async work is still pending applies the changes when the work resolves, like any other update; the commit promise resolves after that (client only)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { async: true } },

	async test({ assert, target, tick, logs }) {
		await tick();
		const [fork, shift, commit] = target.querySelectorAll('button');
		const p = () => target.querySelector('p')?.innerHTML;

		fork.click();
		await tick();
		commit.click();
		await tick();
		assert.equal(p(), '0 0');
		assert.deepEqual(logs.splice(0), ['load 0', 'load 1', 'after fork 0']);

		shift.click();
		await tick();
		assert.equal(p(), '1 1');
		assert.deepEqual(logs.splice(0), ['committed']);
	}
});
