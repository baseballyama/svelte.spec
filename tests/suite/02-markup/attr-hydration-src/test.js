import { defineTest } from '#harness';

export default defineTest({
	spec: ["attr.runtime.hydration-src","attr.runtime.hydration-src-warning"],
	description: "During hydration, a differing src is not re-applied and a dev warning is emitted",
	kind: "runtime",
	modes: ["hydrate"],
	compileOptions: {"dev":true},
	runtimeWarnings: ["hydration_attribute_changed"],
	test: ({ target, assert }) => {
		assert.equal(target.querySelector('img').getAttribute('src'), 'https://example.com/server.png');
	}
});
