import { defineTest } from '#harness';

export default defineTest({
	spec: ['lib.store.writable.invalidate-unsubscribe'],
	description: 'A subscriber unsubscribed by an earlier subscriber invalidate callback during set is not notified',
	kind: 'runtime',

	test({ module: m, assert }) {
		const s = m.writable(0);
		const log = [];
		let u2;
		s.subscribe(
			(v) => log.push(`a${v}`),
			() => u2?.()
		);
		u2 = s.subscribe((v) => log.push(`b${v}`));
		s.set(1);
		assert.deepEqual(log, ['a0', 'b0', 'a1']);
	}
});
