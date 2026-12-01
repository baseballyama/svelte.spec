import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.lifecycle.not-connected'],
	description: 'An element removed again before the creating microtask runs never creates an instance (client only)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { customElement: true },

	async test({ assert, flushSync, logs }) {
		const el = document.createElement('ce-t-not-connected');
		document.body.append(el);
		el.remove();
		await Promise.resolve();
		await Promise.resolve();
		flushSync();
		assert.equal(el.shadowRoot.innerHTML, '');
		assert.deepEqual(logs, []);
	}
});
