import { defineTest } from '#harness';

export default defineTest({
	spec: ["ce.event.remove-before-creation"],
	description: "A listener added and removed before the instance exists is not called for component events (the reference implementation still calls it) (client only: custom element classes exist only on the client)",
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { customElement: true },

	async test({ assert, flushSync, logs, target }) {
		const el = document.createElement('ce-t-event-remove-early');
		const seen = [];
		const listener = () => seen.push('called');
		el.addEventListener('greet', listener);
		el.removeEventListener('greet', listener);
		document.body.append(el);
		await Promise.resolve();
		el.shadowRoot.querySelector('button').click();
		assert.deepEqual(seen, []);
		el.remove();
	}
});
