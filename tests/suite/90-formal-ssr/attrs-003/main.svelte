<script>
	import { hydrate, unmount } from 'svelte';
	import Self from './main.svelte';

	let { start = 0 } = $props();

	/** The values of the state variables in the two steps. */
	const S = [{ a: 2, b: 3, s: 'a', u: 'k', f: true, xs: [1, 3, 4, 5], os: [{ id: 3, t: 'p&q' }, { id: 4, t: 'a<b' }], tag: 'div' }, { a: 2, b: 3, s: 'b>c', u: '', f: true, xs: [], os: [{ id: 3, t: 'p&q' }, { id: 4, t: 'a<b' }], tag: 'b' }];
	let a = $state(S[start].a);
	let b = $state(S[start].b);
	let s = $state(S[start].s);
	let u = $state(S[start].u);
	let f = $state(S[start].f);
	let xs = $state(S[start].xs);
	let os = $state(S[start].os);
	let tag = $state(S[start].tag);
	const next = () => { s = S[1].s; u = S[1].u; xs = S[1].xs; tag = S[1].tag; };

	// the server output around this instance, before hydration (the test reads it in hydrate mode)
	const o = typeof document === 'undefined' ? null : document.querySelector('output');
	const pre = { html: o ? o.parentNode.innerHTML : '', elements: o ? [...o.querySelectorAll('*')] : [] };
	export const api = { Self, hydrate, unmount, pre };
</script>

<output><div title={s} data-x={a > 4 ? 'big' : 'small'} style="width: {a}px">x{a > 4}</div></output>
<button onclick={next}>next</button>
