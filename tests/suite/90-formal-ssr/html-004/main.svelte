<script>
	import { hydrate, unmount } from 'svelte';
	import Self from './main.svelte';

	let { start = 0 } = $props();

	/** The values of the state variables in the two steps. */
	const S = [{ a: 9, b: 2, s: 'p&q', u: 'p&q', f: false, xs: [3, 5, 4], os: [{ id: 5, t: 'a<b' }, { id: 4, t: 'a<b' }, { id: 2, t: 'a<b' }, { id: 1, t: 'b>c' }], tag: 'span' }, { a: 8, b: 2, s: 'p&q', u: null, f: true, xs: [], os: [{ id: 2, t: 'a' }, { id: 5, t: 'a' }, { id: 4, t: 'x y' }, { id: 3, t: '' }], tag: 'span' }];
	let a = $state(S[start].a);
	let b = $state(S[start].b);
	let s = $state(S[start].s);
	let u = $state(S[start].u);
	let f = $state(S[start].f);
	let xs = $state(S[start].xs);
	let os = $state(S[start].os);
	let tag = $state(S[start].tag);
	const next = () => { a = S[1].a; u = S[1].u; f = S[1].f; xs = S[1].xs; os = S[1].os; };

	// the server output around this instance, before hydration (the test reads it in hydrate mode)
	const o = typeof document === 'undefined' ? null : document.querySelector('output');
	const pre = { html: o ? o.parentNode.innerHTML : '', elements: o ? [...o.querySelectorAll('*')] : [] };
	export const api = { Self, hydrate, unmount, pre };
</script>

<output><div>{@html '<b>x</b>y'}</div></output>
<button onclick={next}>next</button>
