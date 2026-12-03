<script>
	import { hydrate, unmount } from 'svelte';
	import Self from './main.svelte';

	let { start = 0 } = $props();

	/** The values of the state variables in the two steps. */
	const S = [{ a: 5, b: 1, s: 'x y', u: 'a', f: false, xs: [1], os: [{ id: 1, t: 'k' }], tag: 'span' }, { a: 4, b: 3, s: 'x y', u: null, f: false, xs: [1], os: [{ id: 2, t: 'b>c' }, { id: 3, t: 'b>c' }, { id: 4, t: 'x y' }], tag: 'span' }];
	let a = $state(S[start].a);
	let b = $state(S[start].b);
	let s = $state(S[start].s);
	let u = $state(S[start].u);
	let f = $state(S[start].f);
	let xs = $state(S[start].xs);
	let os = $state(S[start].os);
	let tag = $state(S[start].tag);
	const next = () => { a = S[1].a; b = S[1].b; u = S[1].u; os = S[1].os; };

	// the server output around this instance, before hydration (the test reads it in hydrate mode)
	const o = typeof document === 'undefined' ? null : document.querySelector('output');
	const pre = { html: o ? o.parentNode.innerHTML : '', elements: o ? [...o.querySelectorAll('*')] : [] };
	export const api = { Self, hydrate, unmount, pre };
</script>

<output><span>{a > 4 ? 'big' : 'small'} / {b % 2 === 0}</span>{u}</output>
<button onclick={next}>next</button>
