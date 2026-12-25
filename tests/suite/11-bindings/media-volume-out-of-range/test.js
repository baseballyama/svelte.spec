import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.media.volume'],
	description: 'A bound volume that the volume setter rejects (the test gives the element the setter of HTML, which throws an IndexSizeError outside 0 to 1) makes the flush throw that exception, and the property and the bound value keep their values (client and hydrate: media bindings are not rendered on the server)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],

	test({ target, assert, flushSync, window }) {
		const [audio] = target.querySelectorAll('audio');
		const [output] = target.querySelectorAll('output');
		assert.equal(audio.volume, 0.5);
		let current = 0.5;
		Object.defineProperty(audio, 'volume', {
			configurable: true,
			get: () => current,
			set(v) {
				if (v < 0 || v > 1) throw new window.DOMException('out of range', 'IndexSizeError');
				current = v;
			}
		});
		target.querySelector('button').click();
		assert.throws(() => flushSync(), { name: 'IndexSizeError' });
		assert.equal(audio.volume, 0.5);
		flushSync();
		assert.equal(output.textContent, '2');
	}
});
