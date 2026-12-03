import { defineTest } from '#harness';

export default defineTest({
	spec: ["lib.easing.sine","lib.easing.expo"],
	description: "sineIn, expoIn, expoOut and expoInOut return exact values at 0 and 1",
	kind: "runtime",
	test({ module, assert }) {
		assert.equal(module.sineIn(1), 1);
		assert.equal(module.sineIn(0), 0);
		assert.equal(module.expoIn(0), 0);
		assert.equal(module.expoInOut(0), 0);
		assert.equal(module.expoOut(1), 1);
		assert.equal(module.expoInOut(1), 1);
	},
});
