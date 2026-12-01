import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.property.readonly', 'bind.natural-size', 'bind.server.omitted'],
	description: 'bind:naturalWidth and bind:naturalHeight are written at setup and on every load event with the current property values',
	kind: 'runtime',
	ssrHtml: '<img alt="" /><output>none none</output>',

	test({ target, assert, flushSync }) {
		const [img] = target.querySelectorAll('img');
		const [output] = target.querySelectorAll('output');
		assert.equal(output.textContent, '0 0');
		Object.defineProperty(img, 'naturalWidth', { value: 640, configurable: true });
		Object.defineProperty(img, 'naturalHeight', { value: 480, configurable: true });
		flushSync();
		assert.equal(output.textContent, '0 0');
		img.dispatchEvent(new window.Event('load'));
		flushSync();
		assert.equal(output.textContent, '640 480');
	}
});
