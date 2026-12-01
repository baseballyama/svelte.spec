import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.lifecycle.deferred'],
	description: 'Connecting an element does not create the instance synchronously; it is created in a microtask queued by connectedCallback (client only)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { customElement: true },

	async test({ assert, logs }) {
		const el = document.createElement('ce-t-deferred');
		document.body.append(el);
		assert.equal(el.shadowRoot.innerHTML, '');
		assert.deepEqual(logs, []);
		await Promise.resolve();
		assert.htmlEqual(el.shadowRoot.innerHTML, '<p>content</p>');
		assert.deepEqual(logs, ['init']);
		el.remove();
	}
});
