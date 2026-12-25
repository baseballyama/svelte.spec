import { defineTest } from '#harness';

function check({ circOut }, assert) {
	// within the tolerance of the conventions of the chapter
	for (const t of [1e-17, -1e-17]) assert.ok(Math.abs(circOut(t)) <= 1e-9, `circOut(${t})`);
	for (const t of [-1e-15, 2.000001]) assert.ok(Number.isNaN(circOut(t)), `circOut(${t})`);
}

export default defineTest({
	spec: ['lib.easing.circ'],
	description:
		'circOut near 0 follows the formula in double arithmetic: t - 1 rounds to -1 for tiny t, so the result is 0 on both sides of 0, and it is NaN only when the computed argument of the square root is negative',
	kind: 'runtime',
	test({ module, assert }) {
		check(module, assert);
	},
	testServer({ module, assert }) {
		check(module, assert);
	}
});
