import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.on.teardown-media', 'legacy.on.forward'],
	description: 'The listener of a forwarding on: directive on a media element is removed when the element is destroyed: the parent handler is not called afterwards',
	kind: 'runtime',
	test({ target, assert, flushSync, logs, window }) {
		const video = target.querySelector('video');
		video.dispatchEvent(new window.Event('play'));
		assert.deepEqual(logs, [['play', 'play']]);
		target.querySelector('button').click();
		flushSync();
		video.dispatchEvent(new window.Event('play'));
		assert.deepEqual(logs, [['play', 'play']]);
	}
});
