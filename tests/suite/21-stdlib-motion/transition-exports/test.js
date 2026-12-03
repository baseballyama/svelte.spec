import { defineTest } from '#harness';

export default defineTest({
	spec: ["lib.transition.exports"],
	description: "svelte/transition exports fade, blur, fly, slide, scale, draw and crossfade",
	modes: ["client","server"],
	kind: "runtime",
	test({ module, assert }) {
		for (const name of ['fade', 'blur', 'fly', 'slide', 'scale', 'draw', 'crossfade']) {
			assert.equal(typeof module[name], 'function', name);
		}
	},
	testServer({ module, assert }) {
		for (const name of ['fade', 'blur', 'fly', 'slide', 'scale', 'draw', 'crossfade']) {
			assert.equal(typeof module[name], 'function', name);
		}
	},
});
