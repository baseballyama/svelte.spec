<script>
	import { hydrate, unmount } from 'svelte';
	import Self from './main.svelte';

	let { start = 0 } = $props();

	/** The values of the state variables in the two steps. */
	const S = [{ a: 3, b: 2, s: 'a<b', u: null, f: true, xs: [2, 4, 5], os: [{ id: 5, t: '' }, { id: 2, t: 'k' }], tag: null }, { a: 3, b: 2, s: 'a<b', u: null, f: true, xs: [2, 4, 5], os: [{ id: 5, t: 'p&q' }, { id: 1, t: 'a' }, { id: 3, t: 'b>c' }], tag: null }];
	let a = $state(S[start].a);
	let b = $state(S[start].b);
	let s = $state(S[start].s);
	let u = $state(S[start].u);
	let f = $state(S[start].f);
	let xs = $state(S[start].xs);
	let os = $state(S[start].os);
	let tag = $state(S[start].tag);
	const next = () => { os = S[1].os; };

	// the server output around this instance, before hydration (the test reads it in hydrate mode)
	const o = typeof document === 'undefined' ? null : document.querySelector('output');
	const pre = { html: o ? o.parentNode.innerHTML : '', elements: o ? [...o.querySelectorAll('*')] : [] };
	export const api = { Self, hydrate, unmount, pre };
</script>

<output><p>n: {u} / {!f}</p><span>v {s} / {!f}</span>{s}</output>
<button onclick={next}>next</button>
