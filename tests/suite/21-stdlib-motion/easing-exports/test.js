import { defineTest } from '#harness';

const EXPECTED = ["backIn","backInOut","backOut","bounceIn","bounceInOut","bounceOut","circIn","circInOut","circOut","cubicIn","cubicInOut","cubicOut","elasticIn","elasticInOut","elasticOut","expoIn","expoInOut","expoOut","linear","quadIn","quadInOut","quadOut","quartIn","quartInOut","quartOut","quintIn","quintInOut","quintOut","sineIn","sineInOut","sineOut"];

export default defineTest({
	spec: ["lib.easing.exports"],
	description: "svelte/easing exports exactly the 31 easing functions",
	kind: "runtime",
	test({ module, assert }) {
		assert.deepEqual(module.names, EXPECTED);
		for (const name of EXPECTED) assert.equal(typeof module.all[name], 'function');
	},
	testServer({ module, assert }) {
		assert.deepEqual(module.names, EXPECTED);
	},
});
