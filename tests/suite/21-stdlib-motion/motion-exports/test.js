import { defineTest } from '#harness';

export default defineTest({
	spec: ["lib.motion.exports"],
	description: "svelte/motion exports Spring, Tween, spring, tweened and prefersReducedMotion",
	modes: ["client","server"],
	kind: "runtime",
	test({ module, assert }) {
		for (const name of ['Spring', 'Tween', 'spring', 'tweened']) assert.equal(typeof module[name], 'function', name);
		assert.equal(typeof module.prefersReducedMotion, 'object');
	},
	testServer({ module, assert }) {
		for (const name of ['Spring', 'Tween', 'spring', 'tweened']) assert.equal(typeof module[name], 'function', name);
		assert.equal(typeof module.prefersReducedMotion, 'object');
	},
});
