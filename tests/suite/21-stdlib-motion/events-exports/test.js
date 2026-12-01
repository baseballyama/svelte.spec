import { defineTest } from '#harness';

export default defineTest({
	spec: ["lib.events.exports"],
	description: "svelte/events exports the function on",
	modes: ["client","server"],
	kind: "runtime",
	test({ module, assert }) {
		assert.equal(typeof module.on, 'function');
	},
	testServer({ module, assert }) {
		assert.equal(typeof module.on, 'function');
	},
});
