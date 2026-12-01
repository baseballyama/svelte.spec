import { defineTest } from '#harness';

export default defineTest({
	spec: ["attr.runtime.muted"],
	description: "muted is applied through the property",
	kind: "runtime",
	modes: ["client"],
	test: ({ target, assert }) => {
		const [a, b] = target.querySelectorAll('video');
		assert.equal(a.muted, true);
		assert.equal(b.muted, false);
	}
});
