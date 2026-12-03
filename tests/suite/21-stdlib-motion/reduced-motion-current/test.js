import { defineTest } from '#harness';

export default defineTest({
	spec: ["lib.motion.reduced.current"],
	description: "prefersReducedMotion.current is the matches value of matchMedia(\"(prefers-reduced-motion: reduce)\") (with a host stub of matchMedia)",
	kind: "runtime",
	modes: ["client"],
	test({ module, assert, window }) {
		const q = '(prefers-reduced-motion: reduce)';
		try {
			window.__specMedia.set(q, false);
			assert.equal(module.prefersReducedMotion.current, false);
			window.__specMedia.set(q, true);
			assert.equal(module.prefersReducedMotion.current, true);
		} finally {
			window.__specMedia.set(q, false);
		}
	},
});
