import { defineTest } from '#harness';

export default defineTest({
	spec: ['lib.motion.interpolate.same', 'lib.motion.interpolate.number', 'lib.motion.interpolate.type-mismatch', 'lib.motion.interpolate.null'],
	description: 'The rule for the same value or a first value NaN takes precedence: NaN to a String does not throw, two equal infinities keep the value, and null to null does not throw, also as the element of an array (client only: frame tasks run in animation frames, which only exist in the browser)',
	kind: 'runtime',
	modes: ['client'],
	test({ module, assert, raf }) {
		const cases = [
			[NaN, 'x', NaN],
			[NaN, null, NaN],
			[NaN, 1, NaN],
			[Infinity, Infinity, Infinity],
			[-Infinity, -Infinity, -Infinity],
			[null, null, null]
		];
		// each pair is also interpolated as the element of an array
		for (const [from, to, during] of cases) {
			const t0 = raf.time;
			const plain = new module.Tween(from, { duration: 100 });
			const nested = new module.Tween([from, 0], { duration: 100 });
			plain.set(to);
			nested.set([to, 10]);
			raf.tick(t0 + 50);
			if (from !== null) assert.ok(Object.is(plain.current, during), String(plain.current));
			assert.ok(Object.is(nested.current[0], during), String(nested.current[0]));
			assert.equal(nested.current[1], 5);
			raf.tick(t0 + 101);
			assert.ok(Object.is(plain.current, to));
			assert.deepEqual(nested.current, [to, 10]);
		}
	}
});
