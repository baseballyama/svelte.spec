import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.batch.merge', 'async.pending.effects-deferred'],
	description: 'An effect that an async expression created in a batch runs when the content is shown, also when the batch has been merged into another batch meanwhile (reduced from the Svelte test async-batch-merge-scheduled-effect)',
	kind: 'runtime',
	isolate: true,
	modes: ['client'],
	compileOptions: { experimental: { async: true } },

	async test({ target, assert, tick, logs }) {
		await tick();
		const [output] = target.querySelectorAll('output');
		assert.htmlEqual(output.innerHTML, '<p>loading a</p><p>loading b</p>');
		for (const button of target.querySelectorAll('button')) {
			assert.deepEqual(logs, []);
			button.click();
			await tick();
		}
		assert.htmlEqual(output.innerHTML, '<p>a2</p><p>b2</p><p>c</p>');
		assert.deepEqual(logs, ['created effect']);
	}
});
