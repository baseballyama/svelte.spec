import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.derived.rerun', 'async.batch.rebase'],
	description: 'An async derived created in a failed snippet while a change that it depends on is held is evaluated again when the change is committed',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	compileOptions: { experimental: { async: true } },

	async test({ assert, target, tick }) {
		await tick();
		const [go, fail, resolve] = target.querySelectorAll('button');
		go.click();
		await tick();
		fail.click();
		await tick();
		await tick();
		assert.equal(target.querySelector('p').textContent, '0 old');

		resolve.click();
		await tick();
		await tick();
		assert.equal(target.querySelector('div').textContent, 'done');
		assert.equal(target.querySelector('p').textContent, '1 new');
	}
});
