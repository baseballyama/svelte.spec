import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.on.teardown-media'],
	description: 'The listener of an on: directive on a svelte:element whose tag is video is removed when the element is destroyed',
	kind: 'runtime',
	test({ target, assert, flushSync, logs, window }) {
		const video = target.querySelector('video');
		video.dispatchEvent(new window.Event('play'));
		assert.deepEqual(logs, ['play']);
		target.querySelector('button').click();
		flushSync();
		video.dispatchEvent(new window.Event('play'));
		assert.deepEqual(logs, ['play']);
	}
});
