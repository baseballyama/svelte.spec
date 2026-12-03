import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.fork.commit'],
	description: 'commit() applies the writes of the fork before it returns, even while the async work of the fork is pending; the DOM is updated when that work settles (client only: fork is unavailable on the server)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { async: true } },

	async test({ assert, target, tick, logs }) {
		await tick();
		const [fork, commit, resolve] = target.querySelectorAll('button');
		const [p] = target.querySelectorAll('p');

		fork.click();
		await tick();
		commit.click();
		assert.deepEqual(logs, ['after commit 1']);
		await tick();
		assert.htmlEqual(p.innerHTML, '0');

		resolve.click();
		await tick();
		assert.htmlEqual(p.innerHTML, '1');
	}
});
