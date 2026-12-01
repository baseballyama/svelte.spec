import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.event.remove', 'ce.event.registration-per-type'],
	description: 'Removing a listener for one event type does not affect its registration for another type (the reference implementation keeps one registration per listener and removes the wrong one) (client only)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { customElement: true },

	async test({ assert }) {
		const el = document.createElement('ce-t-event-remove-type');
		document.body.append(el);
		await Promise.resolve();
		const seen = [];
		const listener = (e) => seen.push(e.detail);
		el.addEventListener('a', listener);
		el.addEventListener('b', listener);
		el.removeEventListener('a', listener);
		el.shadowRoot.querySelector('button').click();
		assert.deepEqual(seen, ['b']);
		el.remove();
	}
});
