import { defineTest } from '#harness';

export default defineTest({
	spec: ["lib.store.exports"],
	description: "svelte/store exports its seven functions in the client and the server variant",
	kind: "runtime",

	test({ module: m, assert }) {
		for (const n of ['writable', 'readable', 'derived', 'readonly', 'get', 'toStore', 'fromStore']) assert.equal(typeof m[n], 'function', n);
	},

	testServer({ module: m, assert }) {
		for (const n of ['writable', 'readable', 'derived', 'readonly', 'get', 'toStore', 'fromStore']) assert.equal(typeof m[n], 'function', n);
	}
});
