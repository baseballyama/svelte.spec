<script>
	import { hydrate, unmount } from 'svelte';
	import Self from './main.svelte';

	let { start = 0 } = $props();

	/** The values of the state variables in the two steps. */
	const S = [{ a: 7, b: 2, s: 'b>c', u: 'x y', f: false, xs: [3], os: [{ id: 3, t: 'a<b' }, { id: 1, t: 'p&q' }, { id: 5, t: 'p&q' }, { id: 2, t: 'a<b' }], tag: 'b' }, { a: 4, b: 2, s: '', u: 'x y', f: false, xs: [3], os: [{ id: 3, t: 'a<b' }, { id: 1, t: 'p&q' }, { id: 5, t: 'p&q' }, { id: 2, t: 'a<b' }], tag: null }];
	let a = $state(S[start].a);
	let b = $state(S[start].b);
	let s = $state(S[start].s);
	let u = $state(S[start].u);
	let f = $state(S[start].f);
	let xs = $state(S[start].xs);
	let os = $state(S[start].os);
	let tag = $state(S[start].tag);
	const next = () => { a = S[1].a; s = S[1].s; tag = S[1].tag; };

	// the server output around this instance, before hydration (the test reads it in hydrate mode)
	const o = typeof document === 'undefined' ? null : document.querySelector('output');
	const pre = { html: o ? o.parentNode.innerHTML : '', elements: o ? [...o.querySelectorAll('*')] : [] };
	export const api = { Self, hydrate, unmount, pre };
</script>

<svelte:head><meta data-gen="a" content={s} /><meta data-gen="b" name={u} /></svelte:head>
<output>{!f}</output>
<button onclick={next}>next</button>
