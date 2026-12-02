import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.event.dispatcher', 'ce.event.dispatcher-not-dom', 'ce.event.remove'],
	description: 'In development mode, component events of a hosted instance reach the listeners of the element as CustomEvents with the dispatched detail, do not bubble to ancestors, and stop after removal (client only)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { customElement: true, dev: true },

	async test({ assert }) {
		const host = document.createElement('div');
		document.body.append(host);
		const el = document.createElement('ce-t-dispatcher-dev');
		host.append(el);
		const seen = [];
		const listener = (e) => seen.push([e instanceof CustomEvent, e.detail]);
		el.addEventListener('custom', listener);
		host.addEventListener('custom', () => seen.push('ancestor'));
		await Promise.resolve();
		el.shadowRoot.querySelector('button').click();
		assert.deepEqual(seen, [[true, { n: 1 }]]);
		el.removeEventListener('custom', listener);
		el.shadowRoot.querySelector('button').click();
		assert.deepEqual(seen, [[true, { n: 1 }]]);
		host.remove();
	}
});
