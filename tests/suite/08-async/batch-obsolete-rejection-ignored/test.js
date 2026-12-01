import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.batch.supersede', 'async.error.boundary'],
	description: 'When a later batch has been committed with its own run of an expression, the rejection of the earlier, now obsolete, run is discarded: it never reaches the failed snippet (client only: the server does not re-evaluate expressions)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { async: true } },

	async test({ assert, target, tick }) {
		await tick();
		const [increment, reject, resolve] = target.querySelectorAll('button');
		const [output] = target.querySelectorAll('output');
		assert.htmlEqual(output.innerHTML, '<p>0: 0</p>');

		increment.click();
		await tick();
		increment.click();
		await tick();
		resolve.click();
		await tick();
		assert.htmlEqual(output.innerHTML, '<p>2: 2</p>');
		reject.click();
		await tick();
		assert.htmlEqual(output.innerHTML, '<p>2: 2</p>');
	}
});
