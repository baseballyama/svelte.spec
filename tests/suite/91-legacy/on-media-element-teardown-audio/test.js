import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.on.teardown-media'],
	description: 'The listener of an on: directive on an audio element is removed when the element is destroyed; the re-created element gets its own listener',
	kind: 'runtime',
	test({ target, assert, flushSync, logs, window }) {
		const audio = target.querySelector('audio');
		audio.dispatchEvent(new window.Event('play'));
		assert.deepEqual(logs, ['play']);
		target.querySelector('button').click();
		flushSync();
		audio.dispatchEvent(new window.Event('play'));
		assert.deepEqual(logs, ['play']);
		target.querySelector('button').click();
		flushSync();
		target.querySelector('audio').dispatchEvent(new window.Event('play'));
		audio.dispatchEvent(new window.Event('play'));
		assert.deepEqual(logs, ['play', 'play']);
	}
});
