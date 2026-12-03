<script module>
	/** The values of the attributes in the two steps (shared by the instances of the test). */
	const S = [{ "foo": null, "bar": { "v": "b" } }, { "foo": "a", "bar": "b" }];

	globalThis.__ssr_int_ce_1_5 = [];
	// x-ssr-int-1-5 is not defined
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

<output><x-ssr-int-1-5 foo={S[start].foo} bar={S[start].bar}></x-ssr-int-1-5></output>
