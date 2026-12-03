<script>
	import { hydrate, unmount } from 'svelte';
	import Self from './main.svelte';

	let { start = 0 } = $props();

	/** The values of the state variables in the two steps. */
	const S = [{ a: 4, b: 7, s: 'x y', u: null, f: false, xs: [3, 4, 1], os: [{ id: 1, t: 'b>c' }, { id: 3, t: 'a' }, { id: 5, t: 'x y' }, { id: 2, t: 'a' }], tag: null }, { a: 4, b: 7, s: 'a<b', u: null, f: false, xs: [4, 1, 3], os: [{ id: 1, t: 'b>c' }, { id: 3, t: 'a' }, { id: 5, t: 'x y' }, { id: 2, t: 'a' }], tag: null }];
	let a = $state(S[start].a);
	let b = $state(S[start].b);
	let s = $state(S[start].s);
	let u = $state(S[start].u);
	let f = $state(S[start].f);
	let xs = $state(S[start].xs);
	let os = $state(S[start].os);
	let tag = $state(S[start].tag);
	const next = () => { s = S[1].s; xs = S[1].xs; };

	// the server output around this instance, before hydration (the test reads it in hydrate mode)
	const o = typeof document === 'undefined' ? null : document.querySelector('output');
	const pre = { html: o ? o.parentNode.innerHTML : '', elements: o ? [...o.querySelectorAll('*')] : [] };
	export const api = { Self, hydrate, unmount, pre };
</script>

<output><p>{u} / {b % 2 === 0}</p><span>v {a + 1}</span></output>
<button onclick={next}>next</button>
