<script>
	import { hydrate, unmount } from 'svelte';
	import Self from './main.svelte';

	let { start = 0 } = $props();

	/** The values of the state variables in the two steps. */
	const S = [{ a: 7, b: 1, s: '', u: 'p&q', f: true, xs: [4, 2], os: [{ id: 4, t: 'a' }, { id: 1, t: 'p&q' }, { id: 3, t: 'x y' }, { id: 5, t: 'a' }], tag: 'b' }, { a: 6, b: 7, s: 'a<b', u: null, f: true, xs: [8, 6], os: [{ id: 4, t: 'x y' }, { id: 2, t: 'a<b' }], tag: null }];
	let a = $state(S[start].a);
	let b = $state(S[start].b);
	let s = $state(S[start].s);
	let u = $state(S[start].u);
	let f = $state(S[start].f);
	let xs = $state(S[start].xs);
	let os = $state(S[start].os);
	let tag = $state(S[start].tag);
	const next = () => { a = S[1].a; b = S[1].b; s = S[1].s; u = S[1].u; xs = S[1].xs; os = S[1].os; tag = S[1].tag; };

	// the server output around this instance, before hydration (the test reads it in hydrate mode)
	const o = typeof document === 'undefined' ? null : document.querySelector('output');
	const pre = { html: o ? o.parentNode.innerHTML : '', elements: o ? [...o.querySelectorAll('*')] : [] };
	export const api = { Self, hydrate, unmount, pre };
</script>

<output><div><svelte:element this={tag} data-a={a > 4 ? 'big' : 'small'}>{'k'}</svelte:element></div></output>
<button onclick={next}>next</button>
