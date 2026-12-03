<script>
	import { hydrate, unmount } from 'svelte';
	import Self from './main.svelte';

	let { start = 0 } = $props();

	/** The values of the state variables in the two steps. */
	const S = [{ a: 4, b: 5, s: 'a', u: 'k', f: true, xs: [1, 4], os: [{ id: 4, t: '' }, { id: 3, t: 'x y' }], tag: 'span' }, { a: 9, b: 4, s: 'p&q', u: null, f: false, xs: [2], os: [{ id: 1, t: 'p&q' }, { id: 5, t: 'k' }, { id: 2, t: 'a' }, { id: 4, t: 'p&q' }], tag: 'span' }];
	let a = $state(S[start].a);
	let b = $state(S[start].b);
	let s = $state(S[start].s);
	let u = $state(S[start].u);
	let f = $state(S[start].f);
	let xs = $state(S[start].xs);
	let os = $state(S[start].os);
	let tag = $state(S[start].tag);
	const next = () => { a = S[1].a; b = S[1].b; s = S[1].s; u = S[1].u; f = S[1].f; xs = S[1].xs; os = S[1].os; };

	// the server output around this instance, before hydration (the test reads it in hydrate mode)
	const o = typeof document === 'undefined' ? null : document.querySelector('output');
	const pre = { html: o ? o.parentNode.innerHTML : '', elements: o ? [...o.querySelectorAll('*')] : [] };
	export const api = { Self, hydrate, unmount, pre };
</script>

<output><div>{#await xs then v}<span>{v + ''}</span>{/await}</div></output>
<button onclick={next}>next</button>
