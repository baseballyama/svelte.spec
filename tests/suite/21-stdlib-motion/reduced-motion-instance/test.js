import { defineTest } from '#harness';

export default defineTest({
	spec: ["lib.motion.reduced.instance","lib.motion.reduced.server"],
	description: "prefersReducedMotion is a MediaQuery; during server rendering its current value is false, also when the host reports that the media query matches",
	modes: ["client","server"],
	kind: "runtime",
	test({ module, assert }) {
		assert.ok(module.prefersReducedMotion instanceof module.MediaQuery);
	},
	testServer({ module, assert }) {
		// (instanceof is not checked here: the harness loads the server build of svelte/reactivity
		// imported by svelte/motion as a separate module instance)
		// the host stub reports that the media query matches: the server value is still false
		const q = '(prefers-reduced-motion: reduce)';
		const previous = window.__specMedia.matches[q];
		window.__specMedia.matches[q] = true;
		try {
			assert.equal(window.matchMedia(q).matches, true);
			assert.equal(module.prefersReducedMotion.current, false);
		} finally {
			window.__specMedia.matches[q] = previous;
		}
	},
});
