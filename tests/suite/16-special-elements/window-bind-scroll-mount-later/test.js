import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-window.bind.scroll-initial'],
	description: 'A svelte:window with bind:scrollY in a component mounted after the initial render reads the window position and does not scroll to the initial value',
	kind: 'runtime',
	html: '<button>toggle</button><output>99</output>',
	test({ target, window, flushSync, logs, assert }) {
		const [output] = target.querySelectorAll('output');
		const saved = Object.getOwnPropertyDescriptor(window, 'scrollY');
		try {
			Object.defineProperty(window, 'scrollY', { value: 40, configurable: true });
			target.querySelector('button').click();
			flushSync();
			assert.equal(output.textContent, '40');
			assert.deepEqual(logs, []);
		} finally {
			if (saved) Object.defineProperty(window, 'scrollY', saved);
			else delete window.scrollY;
		}
	}
});
