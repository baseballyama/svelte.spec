<script module>
	/** The values of the attributes in the two steps (shared by the instances of the test). */
	const S = [{ "foo": "server", "bar": "1", "baz": "b", "qux": "a" }, { "foo": "client", "bar": "a", "baz": "1", "qux": { "v": "1" } }];

	globalThis.__ssr_int_ce_1_2 = [];
	// x-ssr-int-1-2 is not defined
</script>

<script>
	import { hydrate, unmount } from 'svelte';
	import Self from './main.svelte';

	let { start = 0 } = $props();

	// the server output around this instance, before hydration (the test reads it in hydrate mode)
	const o = typeof document === 'undefined' ? null : document.querySelector('output');
	const pre = { html: o ? o.parentNode.innerHTML : '' };
	export const api = { Self, hydrate, unmount, pre, S };
</script>

<output><x-ssr-int-1-2 foo={S[start].foo} bar={S[start].bar} baz={S[start].baz} qux={S[start].qux}></x-ssr-int-1-2></output>
