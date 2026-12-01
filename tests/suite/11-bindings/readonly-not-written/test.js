import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.readonly.not-written'],
	description: 'Assigning the bound value of a read-only binding does not change the element',
	kind: 'runtime',
	modes: ['client', 'hydrate'],

	test({ target, assert, flushSync }) {
		const [video] = target.querySelectorAll('video');
		const [input] = target.querySelectorAll('input');
		const [button] = target.querySelectorAll('button');
		button.click();
		flushSync();
		assert.equal(video.videoWidth, 0);
		assert.notEqual(document.activeElement, input);
	}
});
