import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.compile.css-before-effects'],
	description: 'In legacy mode, when the onMount callback of a new hosted instance runs, the style sheet of the component is already in its shadow root (client only: custom element classes exist only on the client)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { runes: false },

	async test({ assert, logs, flushSync }) {
		const el = document.createElement('ce-t-css-first-effects-legacy');
		document.body.append(el);
		await Promise.resolve();
		flushSync();
		assert.deepEqual(logs, ['mount 1 rgb(0, 128, 0)']);
		el.remove();
	}
});
