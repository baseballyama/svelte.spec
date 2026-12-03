<script>
	import { hydrate, unmount } from 'svelte';
	import Self from './main.svelte';

	let { start = 0 } = $props();

	/** The values of the state variables in the two steps. */
	const S = [{ a: 4, b: 2, s: 'x y', u: 'p&q', f: true, xs: [5], os: [{ id: 5, t: 'b>c' }, { id: 4, t: '' }, { id: 3, t: 'b>c' }], tag: null }, { a: 5, b: 2, s: 'x y', u: 'p&q', f: false, xs: [3, 4, 5], os: [{ id: 5, t: 'b>c' }, { id: 4, t: '' }, { id: 3, t: 'b>c' }], tag: null }];
	let a = $state(S[start].a);
	let b = $state(S[start].b);
	let s = $state(S[start].s);
	let u = $state(S[start].u);
	let f = $state(S[start].f);
	let xs = $state(S[start].xs);
	let os = $state(S[start].os);
	let tag = $state(S[start].tag);
	const next = () => { a = S[1].a; f = S[1].f; xs = S[1].xs; };

	// the server output around this instance, before hydration (the test reads it in hydrate mode)
	const o = typeof document === 'undefined' ? null : document.querySelector('output');
	const pre = { html: o ? o.parentNode.innerHTML : '', elements: o ? [...o.querySelectorAll('*')] : [] };
	export const api = { Self, hydrate, unmount, pre };
</script>

<output><svg width={a + 10 + ''}><g fill={s}><circle r={a + ''}></circle></g></svg></output>
<button onclick={next}>next</button>
