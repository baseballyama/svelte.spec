import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.media.current-time'],
	description: 'A timeupdate event cancels the requested animation frame, and requests a new one only if the media is not paused; so it starts the frames again after a pause (jsdom does not play media: setup.js mocks paused)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	isolate: true,

	test({ target, assert, flushSync, raf }) {
		const [video] = target.querySelectorAll('video');
		const [output] = target.querySelectorAll('output');
		let now = 0;
		const frame = () => {
			raf.tick((now += 16));
			flushSync();
		};
		const event = () => {
			video.dispatchEvent(new window.Event('timeupdate'));
			flushSync();
		};

		// paused: the event cancels the frame that was requested at the setup
		video.currentTime = 1;
		event();
		assert.equal(output.textContent, '1');
		video.currentTime = 2;
		frame();
		assert.equal(output.textContent, '1');

		// playing: the event starts the frames, and each of them requests the next one
		video.playing = true;
		event();
		assert.equal(output.textContent, '2');
		video.currentTime = 3;
		frame();
		assert.equal(output.textContent, '3');
		video.currentTime = 4;
		frame();
		assert.equal(output.textContent, '4');

		// paused again: the frame that was requested still reads the time, and requests no other one
		video.playing = false;
		video.currentTime = 5;
		frame();
		assert.equal(output.textContent, '5');
		video.currentTime = 6;
		frame();
		assert.equal(output.textContent, '5');
	}
});
