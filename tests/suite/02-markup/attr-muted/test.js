import { defineTest } from '#harness';

export default defineTest({
	spec: ["attr.runtime.muted"],
	description: "muted is applied through the property, on the client and after hydration (the muted property is not observable in server output)",
	kind: "runtime",
	test: ({ target, assert }) => {
		const [a, b] = target.querySelectorAll('video');
		assert.equal(a.muted, true);
		assert.equal(b.muted, false);
	}
});
