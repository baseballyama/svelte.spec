<script>
	import { hydrate, unmount } from 'svelte';
	import Self from './main.svelte';

	let { start = 0 } = $props();

	/** The values of the state variables in the two steps. */
	const S = [{ a: 5, b: 1, s: 'p&q', u: null, f: true, xs: [5, 1, 4, 3], os: [{ id: 1, t: 'a' }, { id: 5, t: 'p&q' }, { id: 4, t: 'x y' }, { id: 2, t: 'a<b' }], tag: null }, { a: 5, b: 1, s: '', u: null, f: true, xs: [5, 1], os: [{ id: 5, t: 'b>c' }, { id: 3, t: '' }, { id: 4, t: 'a' }, { id: 2, t: 'a<b' }], tag: null }];
	let a = $state(S[start].a);
	let b = $state(S[start].b);
	let s = $state(S[start].s);
	let u = $state(S[start].u);
	let f = $state(S[start].f);
	let xs = $state(S[start].xs);
	let os = $state(S[start].os);
	let tag = $state(S[start].tag);
	const next = () => { s = S[1].s; xs = S[1].xs; os = S[1].os; };

	// the server output around this instance, before hydration (the test reads it in hydrate mode)
	const o = typeof document === 'undefined' ? null : document.querySelector('output');
	const pre = { html: o ? o.parentNode.innerHTML : '', elements: o ? [...o.querySelectorAll('*')] : [] };
	export const api = { Self, hydrate, unmount, pre };
</script>

<output><div>{@html '<span>n</span>'}</div></output>
<button onclick={next}>next</button>
