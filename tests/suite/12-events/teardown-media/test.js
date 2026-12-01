import { defineTest } from '#harness';

export default defineTest({
	spec: ["event.attach.teardown-media"],
	description: "Listeners of a media element are removed when the element is destroyed",
	kind: 'runtime',
	compileOptions: { runes: true },
	modes: ['client', 'hydrate'],
	test({ target, assert, logs, window, instance, flushSync }) {
		const video = instance.get();
		video.dispatchEvent(new window.Event('play'));
		target.querySelector('button').click();
		flushSync();
		video.dispatchEvent(new window.Event('play'));
		assert.deepEqual(logs, ['play']);
	}
});
