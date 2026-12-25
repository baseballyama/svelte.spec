import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.event.dispatcher'],
	description:
		'A component event dispatched by the instance script calls no listener of the element, one dispatched after the creation of the instance does; an undefined detail is null in the event (client only)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { customElement: true },

	async test({ assert, flushSync }) {
		const el = document.createElement('ce-t-dispatcher-creation');
		const seen = [];
		el.addEventListener('custom', (e) => seen.push(e.detail));
		document.body.append(el);
		await Promise.resolve();
		flushSync();
		assert.deepEqual(seen, ['mounted', null]);
		el.remove();
	}
});
