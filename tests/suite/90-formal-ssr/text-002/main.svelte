<script>
	import { hydrate, unmount } from 'svelte';
	import Self from './main.svelte';

	let { start = 0 } = $props();

	/** The values of the state variables in the two steps. */
	const S = [{ a: 0, b: 5, s: 'k', u: 'k', f: false, xs: [3, 2, 4], os: [{ id: 1, t: 'x y' }, { id: 2, t: 'x y' }, { id: 5, t: 'a' }], tag: 'span' }, { a: 0, b: 5, s: 'b>c', u: 'a', f: true, xs: [4, 5], os: [{ id: 1, t: 'x y' }, { id: 2, t: 'x y' }, { id: 5, t: 'a' }], tag: 'span' }];
	let a = $state(S[start].a);
	let b = $state(S[start].b);
	let s = $state(S[start].s);
	let u = $state(S[start].u);
	let f = $state(S[start].f);
	let xs = $state(S[start].xs);
	let os = $state(S[start].os);
	let tag = $state(S[start].tag);
	const next = () => { s = S[1].s; u = S[1].u; f = S[1].f; xs = S[1].xs; };

	// the server output around this instance, before hydration (the test reads it in hydrate mode)
	const o = typeof document === 'undefined' ? null : document.querySelector('output');
	const pre = { html: o ? o.parentNode.innerHTML : '', elements: o ? [...o.querySelectorAll('*')] : [] };
	export const api = { Self, hydrate, unmount, pre };
</script>

<output><p>{s} / {s}</p><span>n: {a > 4} / {b % 2 === 0}</span></output>
<button onclick={next}>next</button>
