import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.lifecycle.deferred', 'ce.lifecycle.move'],
	description: 'An element connected, moved, disconnected and connected again in the same task queues several creating microtasks, but only one instance is created (connectedCallback step 4) (client only)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { customElement: true },

	async test({ assert, flushSync, logs }) {
		const a = document.createElement('div');
		const b = document.createElement('div');
		document.body.append(a, b);
		const el = document.createElement('ce-t-connect-repeated');
		a.append(el);
		b.append(el);
		el.remove();
		a.append(el);
		assert.equal(el.shadowRoot.innerHTML, '');
		await Promise.resolve();
		await Promise.resolve();
		flushSync();
		assert.htmlEqual(el.shadowRoot.innerHTML, '<p>content</p>');
		assert.equal(el.shadowRoot.querySelectorAll('p').length, 1);
		assert.deepEqual(logs, ['init']);
		a.remove();
		b.remove();
	}
});
