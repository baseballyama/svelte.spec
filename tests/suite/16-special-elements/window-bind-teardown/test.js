import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-window.bind.teardown'],
	description: 'Window bindings stop updating after the component is destroyed',
	kind: 'runtime',
	test({ target, window, flushSync, assert }) {
		const original = window.innerWidth;
		target.querySelector('button').click();
		flushSync();
		try {
			window.innerWidth = 123;
			window.dispatchEvent(new window.Event('resize'));
			flushSync();
			assert.equal(target.querySelector('output').textContent, String(original));
		} finally {
			window.innerWidth = original;
		}
	}
});
