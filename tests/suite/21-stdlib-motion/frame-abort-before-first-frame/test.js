import { defineTest } from '#harness';

export default defineTest({
	spec: ['lib.motion.frame.next-frame', 'lib.motion.frame.abort', 'lib.motion.tween.frames', 'lib.motion.tween.end'],
	description:
		'A frame task that is aborted before the next animation frame is never called, and a stopped movement neither follows its curve nor ends at its target (client only: animation frames)',
	kind: 'runtime',
	modes: ['client'],
	test({ module, assert, raf }) {
		let calls = 0;
		const easing = (x) => (calls++, x);
		const tween = new module.Tween(0, { duration: 100, easing });
		tween.set(100);
		tween.set(7, { duration: 0 });
		raf.tick(10);
		raf.tick(50);
		raf.tick(200);
		assert.equal(calls, 0);
		assert.equal(tween.current, 7);

		const spring = new module.Spring(0);
		spring.set(100);
		spring.set(7, { instant: true });
		raf.tick(216);
		raf.tick(232);
		assert.equal(spring.current, 7);
	}
});
