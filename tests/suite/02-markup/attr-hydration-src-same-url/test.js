import { defineTest } from '#harness';

export default defineTest({
	spec: ["attr.runtime.hydration-src-warning", "attr.runtime.hydration-src"],
	description: "No warning when the server and client strings differ but resolve to the same URL (src) or the same candidates (srcset)",
	kind: "runtime",
	modes: ["hydrate"],
	compileOptions: {"dev":true},
	runtimeWarnings: [],
	test: ({ target, assert }) => {
		const [a, b] = target.querySelectorAll('img');
		// the server-rendered values are kept
		assert.equal(a.getAttribute('src'), 'http://localhost/a.png');
		assert.equal(b.getAttribute('srcset'), 'a.png 1x,   b.png 2x');
	}
});
