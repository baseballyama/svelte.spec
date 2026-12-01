import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.media.volume', 'bind.media.muted'],
	description: 'volume and muted take the element values when the bound value is nullish, otherwise set the element; both are read back on volumechange',
	kind: 'runtime',
	modes: ['client', 'hydrate'],

	test({ target, assert, flushSync }) {
		const [a, b] = target.querySelectorAll('audio');
		const [button] = target.querySelectorAll('button');
		const [output] = target.querySelectorAll('output');
		assert.equal(output.textContent, '1 false 0.25 true');
		assert.equal(b.volume, 0.25);
		assert.equal(b.muted, true);

		button.click();
		flushSync();
		assert.equal(b.volume, 0.5);
		assert.equal(b.muted, false);

		a.volume = 0.1;
		a.muted = true;
		a.dispatchEvent(new window.Event('volumechange'));
		flushSync();
		assert.equal(output.textContent, '0.1 true 0.5 0');
	}
});
