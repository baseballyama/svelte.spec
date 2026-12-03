<script>
	import { hydrate, unmount } from 'svelte';
	import Self from './main.svelte';

	let { start = 0 } = $props();

	/** The values of the state variables in the two steps. */
	const S = [{ a: 5, b: 8, s: 'a<b', u: 'b>c', f: false, xs: [3], os: [{ id: 5, t: 'b>c' }], tag: 'b' }, { a: 5, b: 8, s: 'a<b', u: 'x y', f: false, xs: [2, 4], os: [{ id: 4, t: 'k' }], tag: 'b' }];
	let a = $state(S[start].a);
	let b = $state(S[start].b);
	let s = $state(S[start].s);
	let u = $state(S[start].u);
	let f = $state(S[start].f);
	let xs = $state(S[start].xs);
	let os = $state(S[start].os);
	let tag = $state(S[start].tag);
	const next = () => { u = S[1].u; xs = S[1].xs; os = S[1].os; };

	// the server output around this instance, before hydration (the test reads it in hydrate mode)
	const o = typeof document === 'undefined' ? null : document.querySelector('output');
	const pre = { html: o ? o.parentNode.innerHTML : '', elements: o ? [...o.querySelectorAll('*')] : [] };
	export const api = { Self, hydrate, unmount, pre };
</script>

<output><div>{#if f}x{xs.length}{:else if a > 4}<i>{a}</i>{/if}</div></output>
<button onclick={next}>next</button>
