import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.batch.new-content', 'async.batch.wait'],
	description: 'While the new branch of an if block is pending, a second update of the same state does not run the effects of the outgoing branch, which stays as it is (client only: about an update)',
	modes: ['client'],
	kind: 'runtime',
	compileOptions: { experimental: { async: true } },

	async test({ target, assert, tick }) {
		await tick();
		const [set_null, set_empty, resolve] = target.querySelectorAll('button');
		const output = target.querySelector('output');
		assert.htmlEqual(output.innerHTML, 'x');

		set_null.click();
		await tick();
		assert.htmlEqual(output.innerHTML, 'x');

		set_empty.click();
		await tick();
		assert.htmlEqual(output.innerHTML, 'x');

		resolve.click();
		await tick();
		resolve.click();
		await tick();
		assert.htmlEqual(output.innerHTML, 'done');
	}
});
