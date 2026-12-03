import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-window.bind.scroll-write'],
	description: 'Changing a scroll binding after instantiation scrolls the window; null does not. Each change is made 550 ms after the previous read or scroll, beyond the 500 ms bound of the requirement',
	kind: 'runtime',
	timeout: 5000,
	async test({ target, flushSync, logs, assert }) {
		const wait = () => new Promise((f) => setTimeout(f, 550));
		const [y, x, nil] = target.querySelectorAll('button');
		await wait();
		y.click();
		flushSync();
		assert.deepEqual(logs, ['scrollTo 0 200']);
		await wait();
		x.click();
		flushSync();
		assert.deepEqual(logs, ['scrollTo 0 200', 'scrollTo 30 0']);
		await wait();
		nil.click();
		flushSync();
		assert.deepEqual(logs, ['scrollTo 0 200', 'scrollTo 30 0']);
	}
});
