import { defineTest } from '#harness';

export default defineTest({
	spec: ["lib.store.tostore.server"],
	description: "In the server variant a toStore store keeps the value of get at creation; set still calls the set argument",
	kind: "runtime",

	test({ module: m, assert }) {
		assert.equal(typeof m.toStore, 'function');
	},

	testServer({ module: m, assert }) {
		let value = 1;
		const calls = [];
		const s = m.toStore(
			() => value,
			(v) => {
				calls.push(v);
				value = v;
			}
		);
		value = 2;
		assert.equal(m.get(s), 1);
		s.set(3);
		s.update((v) => v + 1);
		assert.deepEqual(calls, [3, 4]);
		assert.equal(m.get(s), 1);
	}
});
