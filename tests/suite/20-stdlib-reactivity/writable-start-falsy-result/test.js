import { defineTest } from '#harness';

export default defineTest({
	spec: ["lib.store.writable.stop-result"],
	description: "A falsy result of start is ignored; a truthy result that is not callable makes the last unsubscribe throw a TypeError",
	kind: "runtime",

	test({ module: m, assert }) {
		m.writable(0, () => 0).subscribe(() => {})();
		m.writable(0, () => null).subscribe(() => {})();
		const u = m.writable(0, () => 5).subscribe(() => {});
		assert.throws(() => u(), TypeError);
	}
});
