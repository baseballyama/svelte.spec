import { defineTest } from '#harness';

export default defineTest({
	spec: ['attr.runtime.muted', 'attr.runtime.update', 'attr.spread.boolean'],
	description: 'muted is applied through the muted property on update too, also from a spread attribute (client only: muted is not reflected by a content attribute)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { runes: true },
	test: ({ target, assert, flushSync }) => {
		const audio = /** @type {HTMLAudioElement} */ (target.querySelector('audio'));
		const video = /** @type {HTMLVideoElement} */ (target.querySelector('video'));
		assert.deepEqual([audio.muted, video.muted], [false, false]);
		target.querySelector('button')?.click();
		flushSync();
		assert.deepEqual([audio.muted, video.muted], [true, true]);
		target.querySelector('button')?.click();
		flushSync();
		assert.deepEqual([audio.muted, video.muted], [false, false]);
	}
});
