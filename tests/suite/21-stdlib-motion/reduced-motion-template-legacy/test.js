import { defineTest } from '#harness';

export default defineTest({
	spec: ["lib.motion.reduced.current","lib.motion.reduced.reactive","lib.motion.reduced.server"],
	description: "Unmarked legacy mode (no runes option and no syntax that marks the component, sec-unmarked-legacy): prefersReducedMotion.current in a template: false on the server, the media query value on the client, updated on change (with a host stub of matchMedia)",
	html: "<p>false</p>",
	kind: "runtime",
	test({ target, assert, flushSync, window }) {
		const q = '(prefers-reduced-motion: reduce)';
		const p = target.querySelector('p');
		try {
			window.__specMedia.set(q, true);
			flushSync();
			assert.equal(p.textContent, 'true');
			window.__specMedia.set(q, false);
			flushSync();
			assert.equal(p.textContent, 'false');
		} finally {
			window.__specMedia.set(q, false);
		}
	},
});
