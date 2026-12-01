import { defineTest } from '#harness';

export default defineTest({
	spec: ["ce.event.remove"],
	description: "A listener removed while the instance exists is no longer called for component events (client only: custom element classes exist only on the client)",
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { customElement: true },

	async test({ assert, flushSync, logs, target }) {
		const el = document.createElement('ce-t-event-remove');
		const seen = [];
		const before = () => seen.push('before');
		const after = () => seen.push('after');
		el.addEventListener('greet', before);
		document.body.append(el);
		await Promise.resolve();
		el.addEventListener('greet', after);
		const button = el.shadowRoot.querySelector('button');
		button.click();
		el.removeEventListener('greet', before);
		el.removeEventListener('greet', after);
		button.click();
		assert.deepEqual(seen, ['before', 'after']);
		el.remove();
	}
});
