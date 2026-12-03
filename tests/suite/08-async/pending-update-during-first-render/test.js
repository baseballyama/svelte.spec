import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.pending.initial', 'async.derived.rerun'],
	description: 'An update made while the content of a boundary is still pending for the first time reruns the async derived that depends on it; when the work settles, the content shows the value of the update, not that of the first run (ported from the reference sample async-update-during-first-render; client only: the server does not update)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { async: true } },

	async test({ assert, target, tick, logs }) {
		const [bump, resolve] = target.querySelectorAll('button');
		const [output] = target.querySelectorAll('output');

		await tick();
		bump.click();
		await tick();
		assert.deepEqual(logs, [0, 1]);
		assert.htmlEqual(output.innerHTML, '');

		resolve.click();
		await tick();
		await tick();
		await new Promise((r) => setTimeout(r, 10));

		assert.htmlEqual(output.innerHTML, '<p>one 1</p>');
		assert.deepEqual(logs, [0, 1]);
	}
});
