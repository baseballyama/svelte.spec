import { defineTest } from '#harness';

export default defineTest({
	spec: ["lib.motion.reduced.server"],
	description: "During server rendering prefersReducedMotion.current is false even when the host reports that the media query matches (the server process has the matchMedia host stub, set to match here)",
	compileOptions: { runes: true },
	html: "<p>false</p>",
	kind: "ssr",
	testServer({ assert }) {
		// the template restored the host stub after reading the value
		assert.notEqual(window.__specMedia.matches['(prefers-reduced-motion: reduce)'], true);
	},
});
