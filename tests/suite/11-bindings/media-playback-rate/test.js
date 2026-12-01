import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.media.playback-rate'],
	description: 'playbackRate sets the element after mount and is read back on ratechange',
	kind: 'runtime',
	modes: ['client', 'hydrate'],

	test({ target, assert, flushSync }) {
		const [video] = target.querySelectorAll('video');
		const [button] = target.querySelectorAll('button');
		const [output] = target.querySelectorAll('output');
		assert.equal(video.playbackRate, 2);
		button.click();
		flushSync();
		assert.equal(video.playbackRate, 0.5);
		video.playbackRate = 3;
		video.dispatchEvent(new window.Event('ratechange'));
		flushSync();
		assert.equal(output.textContent, '3');
	}
});
