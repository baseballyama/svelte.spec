<script>
	import { hydrate, unmount } from 'svelte';
	import Self from './main.svelte';

	let { start = 0 } = $props();

	/** The values of the state variables in the two steps. */
	const S = [{ a: 9, b: 9, s: 'k', u: null, f: false, xs: [3], os: [{ id: 3, t: 'b>c' }, { id: 1, t: '' }, { id: 4, t: 'x y' }, { id: 5, t: 'x y' }], tag: 'div' }, { a: 9, b: 5, s: 'a<b', u: 'a<b', f: false, xs: [3], os: [{ id: 3, t: 'p&q' }], tag: 'div' }];
	let a = $state(S[start].a);
	let b = $state(S[start].b);
	let s = $state(S[start].s);
	let u = $state(S[start].u);
	let f = $state(S[start].f);
	let xs = $state(S[start].xs);
	let os = $state(S[start].os);
	let tag = $state(S[start].tag);
	const next = () => { b = S[1].b; s = S[1].s; u = S[1].u; os = S[1].os; };

	// the server output around this instance, before hydration (the test reads it in hydrate mode)
	const o = typeof document === 'undefined' ? null : document.querySelector('output');
	const pre = { html: o ? o.parentNode.innerHTML : '', elements: o ? [...o.querySelectorAll('*')] : [] };
	export const api = { Self, hydrate, unmount, pre };
</script>

<output><div>[{@html '<i>k</i>'}]</div></output>
<button onclick={next}>next</button>
