<script>
	import { hydrate, unmount } from 'svelte';
	import Self from './main.svelte';

	let { start = 0 } = $props();

	/** The values of the state variables in the two steps. */
	const S = [{ a: 9, b: 7, s: '', u: '', f: false, xs: [5, 3, 1], os: [{ id: 3, t: 'a' }, { id: 4, t: '' }, { id: 5, t: '' }, { id: 2, t: 'a' }], tag: 'b' }, { a: 9, b: 0, s: 'k', u: '', f: true, xs: [5], os: [{ id: 5, t: 'k' }, { id: 2, t: 'x y' }, { id: 3, t: 'k' }], tag: 'b' }];
	let a = $state(S[start].a);
	let b = $state(S[start].b);
	let s = $state(S[start].s);
	let u = $state(S[start].u);
	let f = $state(S[start].f);
	let xs = $state(S[start].xs);
	let os = $state(S[start].os);
	let tag = $state(S[start].tag);
	const next = () => { b = S[1].b; s = S[1].s; f = S[1].f; xs = S[1].xs; os = S[1].os; };

	// the server output around this instance, before hydration (the test reads it in hydrate mode)
	const o = typeof document === 'undefined' ? null : document.querySelector('output');
	const pre = { html: o ? o.parentNode.innerHTML : '', elements: o ? [...o.querySelectorAll('*')] : [] };
	export const api = { Self, hydrate, unmount, pre };
</script>

<output><svelte:boundary><section>{s}</section></svelte:boundary></output>
<button onclick={next}>next</button>
