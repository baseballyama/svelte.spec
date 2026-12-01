import { defineTest } from '#harness';

export default defineTest({
	spec: ["ce.event.dom-listener"],
	description: "A listener added with addEventListener also receives DOM events dispatched on the element (client only: custom element classes exist only on the client)",
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { customElement: true },

	async test({ assert, flushSync, logs, target }) {
		const el = document.createElement('ce-t-event-dom');
		const seen = [];
		el.addEventListener('ping', (e) => seen.push(e.detail));
		document.body.append(el);
		await Promise.resolve();
		el.addEventListener('ping', (e) => seen.push('late ' + e.detail));
		el.dispatchEvent(new CustomEvent('ping', { detail: 0 }));
		el.shadowRoot.querySelector('button').click();
		assert.deepEqual(seen, [0, 'late 0', 1, 'late 1']);
		el.remove();
	}
});
