import { defineTest } from '#harness';

export default defineTest({
	spec: ['transition.run.fill'],
	description:
		'An intro that finishes during the delay of the outro that replaces it keeps the styles of its last keyframe until that outro starts',
	kind: 'runtime',

	test({ assert, target, flushSync, raf }) {
		const button = target.querySelector('button');
		button.click();
		flushSync();
		const p = target.querySelector('p');
		raf.tick(50);
		button.click();
		flushSync();
		raf.tick(100);
		raf.tick(120);
		assert.equal(p.style.opacity, '0.5');
		raf.tick(149);
		assert.equal(p.style.opacity, '0.5');
		raf.tick(150);
		raf.tick(175);
		assert.equal(p.style.opacity, '0.375');
		raf.tick(250);
		assert.equal(target.querySelector('p'), null);
	}
});
