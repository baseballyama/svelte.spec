import { defineTest } from '#harness';

export default defineTest({
	spec: ["lib.store.fromstore.server","lib.store.fromstore.setter"],
	description: "In the server variant current reads the store with get on every access, and assigning calls set",
	kind: "runtime",

	test({ module: m, assert }) {
		assert.equal(typeof m.fromStore, 'function');
	},

	testServer({ module: m, assert }) {
		const s = m.writable(1);
		const f = m.fromStore(s);
		assert.equal(f.current, 1);
		f.current = 2;
		assert.equal(f.current, 2);
		assert.equal(m.get(s), 2);
		const r = m.fromStore(m.readable(3));
		assert.equal(r.current, 3);
		assert.equal(Object.getOwnPropertyDescriptor(r, 'current').set, undefined);
	}
});
