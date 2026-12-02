import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-window.bind.inner-width', 'svelte-window.bind.inner-height', 'svelte-window.bind.device-pixel-ratio'],
	description: 'In legacy mode, window bindings to plain let variables are read on instantiation and after resize',
	kind: 'runtime',
	ssrHtml: '<output>x@</output>',
	test({ target, window, flushSync, assert }) {
		const [output] = target.querySelectorAll('output');
		assert.equal(output.textContent, `${window.innerWidth}x${window.innerHeight}@${window.devicePixelRatio}`);
		const saved = ['innerWidth', 'innerHeight', 'devicePixelRatio'].map((k) => [k, Object.getOwnPropertyDescriptor(window, k)]);
		try {
			Object.defineProperty(window, 'innerWidth', { value: 567, configurable: true });
			Object.defineProperty(window, 'innerHeight', { value: 456, configurable: true });
			Object.defineProperty(window, 'devicePixelRatio', { value: 2, configurable: true });
			window.dispatchEvent(new window.Event('resize'));
			flushSync();
			assert.equal(output.textContent, '567x456@2');
		} finally {
			for (const [k, d] of saved) {
				if (d) Object.defineProperty(window, k, d);
				else delete window[k];
			}
		}
	}
});
