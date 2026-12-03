<script>
	import { hydrate, unmount } from 'svelte';
	import Self from './main.svelte';

	let { start = 0 } = $props();

	/** The values of the state variables in the two steps. */
	const S = [{ a: 8, b: 3, s: 'x y', u: 'x y', f: true, xs: [5, 1, 4, 3], os: [{ id: 3, t: 'b>c' }, { id: 1, t: 'p&q' }], tag: 'b' }, { a: 8, b: 3, s: '', u: 'x y', f: true, xs: [4, 5, 1, 2], os: [{ id: 3, t: 'b>c' }, { id: 1, t: 'p&q' }], tag: 'div' }];
	let a = $state(S[start].a);
	let b = $state(S[start].b);
	let s = $state(S[start].s);
	let u = $state(S[start].u);
	let f = $state(S[start].f);
	let xs = $state(S[start].xs);
	let os = $state(S[start].os);
	let tag = $state(S[start].tag);
	const next = () => { s = S[1].s; xs = S[1].xs; tag = S[1].tag; };

	// the server output around this instance, before hydration (the test reads it in hydrate mode)
	const o = typeof document === 'undefined' ? null : document.querySelector('output');
	const pre = { html: o ? o.parentNode.innerHTML : '', elements: o ? [...o.querySelectorAll('*')] : [] };
	export const api = { Self, hydrate, unmount, pre };
</script>

<svelte:head><meta data-gen="a" content={a > 4 ? 'big' : 'small'} /><meta data-gen="b" name={u} /></svelte:head>
<output>x{b * 2}</output>
<button onclick={next}>next</button>
