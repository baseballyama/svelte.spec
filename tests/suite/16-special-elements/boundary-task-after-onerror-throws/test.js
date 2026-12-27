import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-boundary.timing', 'svelte-boundary.onerror', 'svelte-boundary.failed'],
	description: 'When the onerror function of a boundary throws and no boundary handles the exception, another boundary that took an exception in the same flush still calls its onerror and renders its failed snippet',
	kind: 'runtime',
	modes: ['client'],
	async test({ target, instance, assert, flushSync, logs }) {
		instance.fail();
		assert.throws(() => flushSync(), /from onerror/);
		flushSync();
		await new Promise((resolve) => setTimeout(resolve));
		assert.deepEqual(logs, ['two']);
		assert.htmlEqual(target.innerHTML, 'failed two');
	}
});
