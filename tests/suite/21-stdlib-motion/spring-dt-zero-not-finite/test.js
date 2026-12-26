import { defineTest } from '#harness';

export default defineTest({
	spec: ['lib.motion.spring.dt-zero', 'lib.motion.spring.step'],
	description:
		'In a frame with a time step of 0 the new value is NaN when the sum of the velocity and the acceleration is not finite: with a stiffness or damping of NaN, and by overflow (client only: frame tasks run in animation frames, which only exist in the browser)',
	kind: 'runtime',
	modes: ['client'],
	test({ module: m, assert, raf }) {
		const finite = new m.Spring(0);
		const stiffness = new m.Spring(0, { stiffness: NaN });
		const damping = new m.Spring(0, { damping: NaN });
		// the distance to the target overflows, so the acceleration is not finite
		const overflow = new m.Spring(-Number.MAX_VALUE);
		finite.set(10);
		stiffness.set(10);
		damping.set(10);
		overflow.set(Number.MAX_VALUE);
		raf.tick(raf.time);
		assert.equal(finite.current, 0);
		assert.ok(Number.isNaN(stiffness.current));
		assert.ok(Number.isNaN(damping.current));
		assert.ok(Number.isNaN(overflow.current));
		// these springs never settle: stop their animations
		for (const s of [finite, stiffness, damping, overflow]) s.set(0, { instant: true });
	}
});
