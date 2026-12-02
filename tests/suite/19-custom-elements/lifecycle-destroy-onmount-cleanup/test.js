import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.lifecycle.destroy', 'ce.lifecycle.target'],
	description: 'Ported from custom-elements-samples/ondestroy: the cleanup returned by onMount and onDestroy callbacks run when a disconnected element destroys its instance (client only)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { customElement: true, runes: false },

	async test({ assert, logs, flushSync }) {
		const el = document.createElement('ce-t-destroy-onmount');
		document.body.append(el);
		await Promise.resolve();
		flushSync();
		assert.deepEqual(logs, ['mount ce-t-destroy-onmount']);
		el.remove();
		await Promise.resolve();
		assert.deepEqual(logs.slice(1).sort(), ['onDestroy', 'onMount cleanup']);
	}
});
