<script>
	import { hydrate, unmount } from 'svelte';
	import Self from './main.svelte';

	let { start = 0 } = $props();

	/** The values of the state variables in the two steps. */
	const S = [{ a: 0, b: 2, s: 'p&q', u: 'a', f: true, xs: [], os: [{ id: 5, t: 'k' }, { id: 4, t: 'b>c' }, { id: 3, t: 'x y' }, { id: 1, t: 'a<b' }], tag: null }, { a: 0, b: 2, s: 'p&q', u: 'a', f: true, xs: [3, 5], os: [{ id: 5, t: 'k' }, { id: 4, t: 'b>c' }, { id: 3, t: 'x y' }, { id: 1, t: 'a<b' }], tag: null }];
	let a = $state(S[start].a);
	let b = $state(S[start].b);
	let s = $state(S[start].s);
	let u = $state(S[start].u);
	let f = $state(S[start].f);
	let xs = $state(S[start].xs);
	let os = $state(S[start].os);
	let tag = $state(S[start].tag);
	const next = () => { xs = S[1].xs; };

	// the server output around this instance, before hydration (the test reads it in hydrate mode)
	const o = typeof document === 'undefined' ? null : document.querySelector('output');
	const pre = { html: o ? o.parentNode.innerHTML : '', elements: o ? [...o.querySelectorAll('*')] : [] };
	export const api = { Self, hydrate, unmount, pre };
</script>

<output><div>{#await s then v}<span>{v + ''}</span>{/await}</div></output>
<button onclick={next}>next</button>
