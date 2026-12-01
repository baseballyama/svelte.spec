import { defineTest } from '#harness';

const expected = {
	"svelte": [
		"createContext",
		"createRawSnippet",
		"flushSync",
		"getAbortSignal",
		"getAllContexts",
		"getContext",
		"hasContext",
		"mount",
		"onDestroy",
		"onMount",
		"setContext",
		"settled",
		"tick",
		"unmount",
		"untrack"
	],
	"svelte/store": [
		"derived",
		"fromStore",
		"get",
		"readable",
		"readonly",
		"toStore",
		"writable"
	],
	"svelte/reactivity": [
		"MediaQuery",
		"SvelteDate",
		"SvelteMap",
		"SvelteSet",
		"SvelteURL",
		"SvelteURLSearchParams",
		"createSubscriber"
	],
	"svelte/transition": [
		"blur",
		"crossfade",
		"draw",
		"fade",
		"fly",
		"scale",
		"slide"
	],
	"svelte/animate": [
		"flip"
	],
	"svelte/events": [
		"on"
	],
	"svelte/attachments": [
		"createAttachmentKey",
		"fromAction"
	]
};

export default defineTest({
	spec: ["conformance.runtime.exports", "conformance.runtime.exports.core"],
	description: "The core profile provides the exports of its public modules (svelte, svelte/store, svelte/reactivity, svelte/transition, svelte/animate, svelte/events, svelte/attachments) as functions",
	kind: "runtime",
	test: function ({ module, assert }) {
		for (const [name, exports] of Object.entries(expected)) {
			for (const e of exports) assert.equal(typeof module.modules[name][e], 'function', name + ' ' + e);
		}
	},
	testServer: function ({ module, assert }) {
		for (const [name, exports] of Object.entries(expected)) {
			for (const e of exports) assert.equal(typeof module.modules[name][e], 'function', name + ' ' + e);
		}
	}
});
