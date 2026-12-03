import { defineTest } from '#harness';

// Sample points: a grid over [0, 1], the branch boundaries of the piecewise functions and their
// neighbours, and a few points outside [0, 1].
const SAMPLES = [];
for (let i = 0; i <= 40; i++) SAMPLES.push(i / 40);
for (const b of [0.5, 4 / 11, 8 / 11, 0.9, 0.1, 0.2, 0.25, 0.75]) SAMPLES.push(b, b - 1e-7, b + 1e-7);
SAMPLES.push(0.3333, 0.6667, 0.123456, 0.987654);
export default defineTest({
	spec: ["lib.easing.linear"],
	description: "linear returns its argument",
	kind: "runtime",
	test({ module, assert }) {
		for (const t of [0, 0.25, 0.5, 1, -3, 7.5]) assert.equal(module.linear(t), t);
	},
	testServer({ module, assert }) {
		for (const t of [0, 0.25, 0.5, 1, -3, 7.5]) assert.equal(module.linear(t), t);
	},
});
