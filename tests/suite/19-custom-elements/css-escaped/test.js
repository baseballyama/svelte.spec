import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.compile.css-injected'],
	description: 'Ported from runtime-browser/custom-elements-samples/escaped-css: a CSS escape in the style sheet of a custom element component keeps its meaning after injection into the shadow root (client only: custom element classes exist only on the client)',
	kind: 'runtime',
	modes: ['client'],

	async test({ assert, flushSync }) {
		const el = document.createElement('ce-t-css-escaped');
		document.body.append(el);
		await Promise.resolve();
		flushSync();
		const icon = el.shadowRoot.querySelector('.icon');
		assert.equal(getComputedStyle(icon, '::before').content, JSON.stringify(String.fromCharCode(0xff)));
		el.remove();
	}
});
