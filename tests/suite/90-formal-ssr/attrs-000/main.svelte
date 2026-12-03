<script>
	import { hydrate, unmount } from 'svelte';
	import Self from './main.svelte';

	let { start = 0 } = $props();

	/** The values of the state variables in the two steps. */
	const S = [{ a: 7, b: 4, s: 'x y', u: null, f: false, xs: [3, 1], os: [{ id: 4, t: 'k' }, { id: 3, t: 'a' }, { id: 2, t: 'k' }, { id: 1, t: 'x y' }], tag: 'span' }, { a: 9, b: 8, s: 'x y', u: null, f: false, xs: [], os: [{ id: 4, t: 'k' }, { id: 3, t: 'a' }, { id: 2, t: 'k' }, { id: 1, t: 'x y' }], tag: 'b' }];
	let a = $state(S[start].a);
	let b = $state(S[start].b);
	let s = $state(S[start].s);
	let u = $state(S[start].u);
	let f = $state(S[start].f);
	let xs = $state(S[start].xs);
	let os = $state(S[start].os);
	let tag = $state(S[start].tag);
	const next = () => { a = S[1].a; b = S[1].b; xs = S[1].xs; tag = S[1].tag; };

	// the server output around this instance, before hydration (the test reads it in hydrate mode)
	const o = typeof document === 'undefined' ? null : document.querySelector('output');
	const pre = { html: o ? o.parentNode.innerHTML : '', elements: o ? [...o.querySelectorAll('*')] : [] };
	export const api = { Self, hydrate, unmount, pre };
</script>

<output><div title={f ? s : null} class="k {s}" class:big={f} style="width: {a}px" style:color={f ? 'red' : null}><div><b>{b}</b></div></div></output>
<button onclick={next}>next</button>
