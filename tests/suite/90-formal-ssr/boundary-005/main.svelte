<script>
	import { hydrate, unmount } from 'svelte';
	import Self from './main.svelte';

	let { start = 0 } = $props();

	/** The values of the state variables in the two steps. */
	const S = [{ a: 3, b: 1, s: 'a<b', u: null, f: true, xs: [3], os: [{ id: 3, t: 'k' }, { id: 5, t: 'a<b' }, { id: 1, t: 'a' }, { id: 4, t: 'k' }], tag: 'b' }, { a: 3, b: 1, s: 'a<b', u: null, f: true, xs: [6, 8], os: [{ id: 3, t: 'k' }, { id: 5, t: 'a<b' }, { id: 1, t: 'a' }, { id: 4, t: 'k' }], tag: 'div' }];
	let a = $state(S[start].a);
	let b = $state(S[start].b);
	let s = $state(S[start].s);
	let u = $state(S[start].u);
	let f = $state(S[start].f);
	let xs = $state(S[start].xs);
	let os = $state(S[start].os);
	let tag = $state(S[start].tag);
	const next = () => { xs = S[1].xs; tag = S[1].tag; };

	// the server output around this instance, before hydration (the test reads it in hydrate mode)
	const o = typeof document === 'undefined' ? null : document.querySelector('output');
	const pre = { html: o ? o.parentNode.innerHTML : '', elements: o ? [...o.querySelectorAll('*')] : [] };
	export const api = { Self, hydrate, unmount, pre };
</script>

<output><svelte:boundary><section>y z{'k'}</section></svelte:boundary></output>
<button onclick={next}>next</button>
