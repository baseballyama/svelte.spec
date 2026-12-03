import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.fork.commit', 'async.batch.independent'],
	description: 'When the async work of a fork has already settled, commit() updates the DOM synchronously, before it returns; an unrelated update made while the fork was pending is applied at once (client only: fork is unavailable on the server)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { async: true } },

	async test({ assert, target, tick, flushSync, logs }) {
		await tick();
		const [x, y, resolve, commit] = target.querySelectorAll('button');
		const [p] = target.querySelectorAll('p');
		y.click();
		await tick();
		resolve.click();
		await tick();
		x.click();
		await tick();
		assert.htmlEqual(p.innerHTML, '1 0');

		commit.click();
		assert.htmlEqual(p.innerHTML, '1 1');
	}
});
