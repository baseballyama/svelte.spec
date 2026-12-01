import { defineTest } from '#harness';

export default defineTest({
	spec: ["lib.store.fromstore.setter"],
	description: "current is writable when the store has a set property, and assigning calls set; otherwise it has only a getter",
	kind: "runtime",

	test({ module: m, assert }) {
		const s = m.writable(0);
		const f = m.fromStore(s);
		f.current = 4;
		assert.equal(m.get(s), 4);
		const r = m.fromStore(m.readable(1));
		assert.throws(() => {
			r.current = 2;
		}, TypeError);
		assert.equal(r.current, 1);
		const d = Object.getOwnPropertyDescriptor(r, 'current');
		assert.equal(d.set, undefined);
		assert.equal(typeof d.get, 'function');
	}
});
