import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.property.readonly', 'bind.media.event-table'],
	description: 'videoWidth/videoHeight are read on resize and duration on durationchange, and all are written at setup',
	kind: 'runtime',
	modes: ['client', 'hydrate'],

	test({ target, assert, flushSync }) {
		const [video] = target.querySelectorAll('video');
		const [output] = target.querySelectorAll('output');
		assert.equal(output.textContent, '0 0 NaN');
		Object.defineProperty(video, 'videoWidth', { value: 320, configurable: true });
		Object.defineProperty(video, 'videoHeight', { value: 240, configurable: true });
		Object.defineProperty(video, 'duration', { value: 12.5, configurable: true });
		video.dispatchEvent(new window.Event('resize'));
		flushSync();
		assert.equal(output.textContent, '320 240 NaN');
		video.dispatchEvent(new window.Event('durationchange'));
		flushSync();
		assert.equal(output.textContent, '320 240 12.5');
	}
});
