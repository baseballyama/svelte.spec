import { defineTest } from '#harness';

export default defineTest({
	spec: ["lib.reactivity.exports"],
	description: "svelte/reactivity exports its seven bindings in the client and the server variant",
	kind: "runtime",

	test({ module: m, assert }) {
		for (const name of ['SvelteMap', 'SvelteSet', 'SvelteDate', 'SvelteURL', 'SvelteURLSearchParams', 'MediaQuery', 'createSubscriber']) {
			assert.equal(typeof m[name], 'function', name);
		}
	},

	testServer({ module: m, assert }) {
		for (const name of ['SvelteMap', 'SvelteSet', 'SvelteDate', 'SvelteURL', 'SvelteURLSearchParams', 'MediaQuery', 'createSubscriber']) {
			assert.equal(typeof m[name], 'function', name);
		}
	}
});
