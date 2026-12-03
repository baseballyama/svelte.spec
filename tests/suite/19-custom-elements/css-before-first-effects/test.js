import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.compile.css-before-effects', 'ce.compile.css-injected'],
	description: 'Ported from runtime-browser/custom-elements-samples/host-rune-access-injected-css: when the $effect and onMount callbacks of a new hosted instance first run, the style sheet of the component is already in the root node (the shadow root, or the head without a shadow root) and its rules apply (client only: custom element classes exist only on the client)',
	kind: 'runtime',
	modes: ['client'],

	async test({ assert, logs, flushSync }) {
		const el = document.createElement('ce-t-css-first-effects');
		const light = document.createElement('ce-t-css-first-effects-light');
		document.body.append(el, light);
		await Promise.resolve();
		flushSync();
		// The two hosts are separate roots: only the logs of each instance are ordered.
		assert.deepEqual(logs.filter((l) => !l.startsWith('light')), ['effect 1 rgb(0, 128, 0)', 'mount 1 rgb(0, 128, 0)']);
		assert.deepEqual(logs.filter((l) => l.startsWith('light')), ['light rgb(0, 0, 255)']);
		el.remove();
		light.remove();
	}
});
