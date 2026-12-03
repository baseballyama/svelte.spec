<script>
	import { hydrate, unmount } from 'svelte';
	import Self from './main.svelte';

	let { start = 0 } = $props();

	/** The values of the state variables in the two steps. */
	const S = [{ a: 5, b: 6, s: '', u: 'k', f: true, xs: [5, 2], os: [{ id: 1, t: 'a<b' }, { id: 4, t: 'p&q' }, { id: 2, t: 'b>c' }, { id: 3, t: 'p&q' }], tag: 'b' }, { a: 1, b: 6, s: 'p&q', u: 'b>c', f: false, xs: [4, 2], os: [{ id: 1, t: 'a<b' }, { id: 4, t: 'p&q' }, { id: 2, t: 'b>c' }, { id: 3, t: 'p&q' }], tag: null }];
	let a = $state(S[start].a);
	let b = $state(S[start].b);
	let s = $state(S[start].s);
	let u = $state(S[start].u);
	let f = $state(S[start].f);
	let xs = $state(S[start].xs);
	let os = $state(S[start].os);
	let tag = $state(S[start].tag);
	const next = () => { a = S[1].a; s = S[1].s; u = S[1].u; f = S[1].f; xs = S[1].xs; tag = S[1].tag; };

	// the server output around this instance, before hydration (the test reads it in hydrate mode)
	const o = typeof document === 'undefined' ? null : document.querySelector('output');
	const pre = { html: o ? o.parentNode.innerHTML : '', elements: o ? [...o.querySelectorAll('*')] : [] };
	export const api = { Self, hydrate, unmount, pre };
</script>

<output><div><svelte:element this={tag} data-a={s}>{s}</svelte:element></div></output>
<button onclick={next}>next</button>
