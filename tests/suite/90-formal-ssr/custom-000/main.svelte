<script>
	import { hydrate, unmount } from 'svelte';
	import Self from './main.svelte';

	let { start = 0 } = $props();

	/** The values of the state variables in the two steps. */
	const S = [{ a: 4, b: 1, s: 'p&q', u: 'x y', f: true, xs: [1, 3], os: [{ id: 3, t: '' }, { id: 5, t: 'p&q' }, { id: 4, t: 'b>c' }], tag: 'div' }, { a: 4, b: 1, s: 'k', u: 'b>c', f: false, xs: [8], os: [{ id: 3, t: 'a' }, { id: 1, t: 'a<b' }, { id: 2, t: 'b>c' }, { id: 4, t: 'x y' }], tag: 'b' }];
	let a = $state(S[start].a);
	let b = $state(S[start].b);
	let s = $state(S[start].s);
	let u = $state(S[start].u);
	let f = $state(S[start].f);
	let xs = $state(S[start].xs);
	let os = $state(S[start].os);
	let tag = $state(S[start].tag);
	const next = () => { s = S[1].s; u = S[1].u; f = S[1].f; xs = S[1].xs; os = S[1].os; tag = S[1].tag; };

	// the server output around this instance, before hydration (the test reads it in hydrate mode)
	const o = typeof document === 'undefined' ? null : document.querySelector('output');
	const pre = { html: o ? o.parentNode.innerHTML : '', elements: o ? [...o.querySelectorAll('*')] : [] };
	export const api = { Self, hydrate, unmount, pre };
</script>

<output><my-el data-a={s}><div data-v={f}><span>{a}</span></div></my-el></output>
<button onclick={next}>next</button>
