import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.suspending.positions', 'async.batch.wait'],
	description: 'An await expression in the title element of svelte:head is an async expression: document.title is updated together with the rest of the batch once the expression has settled (client only: document.title of the jsdom document)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { async: true } },

	async test({ assert, target, tick, window }) {
		await tick();
		const [inc, shift] = target.querySelectorAll('button');
		assert.equal(window.document.title, 't1');
		assert.htmlEqual(target.querySelector('p').innerHTML, '1');

		inc.click();
		await tick();
		assert.equal(window.document.title, 't1');
		assert.htmlEqual(target.querySelector('p').innerHTML, '1');

		shift.click();
		await tick();
		assert.equal(window.document.title, 't2');
		assert.htmlEqual(target.querySelector('p').innerHTML, '2');
	}
});
