import { defineTest } from '#harness';

export default defineTest({
	spec: ["lib.motion.legacy.tweened.immediate","lib.motion.legacy.tweened.update"],
	description: "A tweened store created with undefined is set immediately, and update then receives the new value (ported from tests/motion: updates correctly when initialized with a null-ish value)",
	modes: ["client","server"],
	kind: "runtime",
	test({ module, assert }) {
		const get = (store) => {
			let v;
			store.subscribe((x) => (v = x))();
			return v;
		};
		const size = module.tweened(undefined, { duration: 0 });
		size.set(10);
		assert.equal(get(size), 10);
		size.update((v) => v + 10);
		assert.equal(get(size), 20);
		const other = module.tweened(null);
		other.update((target, value) => {
			assert.equal(target, null);
			assert.equal(value, null);
			return 5;
		});
		assert.equal(get(other), 5);
	},
	testServer({ module, assert }) {
		const size = module.tweened(undefined, { duration: 0 });
		size.set(10);
		size.update((v) => v + 10);
		let v;
		size.subscribe((x) => (v = x))();
		assert.equal(v, 20);
	},
});
