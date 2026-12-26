import { defineTest } from '#harness';

export default defineTest({
	spec: ['event.attach.teardown-media'],
	description:
		'The managed listeners of a media element are removed when it is destroyed, also those of spread attributes (present at creation or added by an update) and of svelte:element (no server mode: nothing is dispatched there)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],

	test({ assert, target, instance, flushSync, logs, window }) {
		instance.update();
		flushSync();
		const videos = [...target.querySelectorAll('video')];
		for (const video of videos) video.dispatchEvent(new window.Event('play'));
		assert.deepEqual(logs, ['plain', 'spread', 'late', 'dynamic']);
		logs.length = 0;

		instance.hide();
		flushSync();
		assert.equal(target.querySelector('video'), null);
		for (const video of videos) video.dispatchEvent(new window.Event('play'));
		assert.deepEqual(logs, []);
	}
});
