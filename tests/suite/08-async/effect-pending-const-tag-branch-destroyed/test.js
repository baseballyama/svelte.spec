import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.pending.destroyed-work', 'async.effect-pending.count'],
	description: 'When a branch is removed while an async const tag in it is pending, the work of the const tag and of the content that waits for it stops counting for $effect.pending(), even though the promise never settles',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	isolate: true,
	compileOptions: { experimental: { async: true } },

	async test({ assert, target, tick }) {
		const [toggle] = target.querySelectorAll('button');
		const [span] = target.querySelectorAll('span');

		await tick();
		assert.equal(span.textContent, '0');

		toggle.click();
		await tick();
		assert.notEqual(span.textContent, '0');

		toggle.click();
		await tick();
		await tick();
		assert.equal(target.querySelector('p'), null);
		assert.equal(span.textContent, '0');
	}
});
