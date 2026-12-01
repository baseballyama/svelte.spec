import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.lifecycle.destroy'],
	description: 'An element that stays disconnected for a microtask destroys its instance: teardowns run and its nodes are removed (client only)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { customElement: true },

	async test({ assert, flushSync, logs }) {
		const el = document.createElement('ce-t-destroy');
		document.body.append(el);
		await Promise.resolve();
		flushSync();
		el.remove();
		assert.htmlEqual(el.shadowRoot.innerHTML, '<p>content</p>');
		assert.deepEqual(logs, []);
		await Promise.resolve();
		assert.equal(el.shadowRoot.innerHTML, '');
		assert.deepEqual(logs.slice().sort(), ['destroy', 'teardown']);
	}
});
