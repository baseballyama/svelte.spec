<script>
	import { hydrate, unmount } from 'svelte';
	import Self from './main.svelte';

	let { start = 0 } = $props();

	/** The values of the state variables in the two steps. */
	const S = [{ a: 6, b: 2, s: '', u: 'p&q', f: true, xs: [5, 2, 1], os: [], tag: 'b' }, { a: 6, b: 2, s: 'a<b', u: 'p&q', f: true, xs: [5, 2, 1], os: [{ id: 1, t: 'x y' }, { id: 5, t: 'x y' }, { id: 2, t: '' }, { id: 4, t: 'b>c' }], tag: 'b' }];
	let a = $state(S[start].a);
	let b = $state(S[start].b);
	let s = $state(S[start].s);
	let u = $state(S[start].u);
	let f = $state(S[start].f);
	let xs = $state(S[start].xs);
	let os = $state(S[start].os);
	let tag = $state(S[start].tag);
	const next = () => { s = S[1].s; os = S[1].os; };

	// the server output around this instance, before hydration (the test reads it in hydrate mode)
	const o = typeof document === 'undefined' ? null : document.querySelector('output');
	const pre = { html: o ? o.parentNode.innerHTML : '', elements: o ? [...o.querySelectorAll('*')] : [] };
	export const api = { Self, hydrate, unmount, pre };
</script>

<output><p>v {s} / {b}</p><span>v {a > 4 ? 'big' : 'small'}</span><span>{s} / {s + '!'}</span></output>
<button onclick={next}>next</button>
