<script>
	import { hydrate, unmount } from 'svelte';
	import Self from './main.svelte';

	let { start = 0 } = $props();

	/** The values of the state variables in the two steps. */
	const S = [{ a: 5, b: 1, s: 'k', u: 'a<b', f: false, xs: [], os: [], tag: 'b' }, { a: 5, b: 1, s: 'k', u: 'p&q', f: false, xs: [1], os: [{ id: 2, t: 'k' }, { id: 3, t: 'a<b' }, { id: 5, t: 'x y' }], tag: 'span' }];
	let a = $state(S[start].a);
	let b = $state(S[start].b);
	let s = $state(S[start].s);
	let u = $state(S[start].u);
	let f = $state(S[start].f);
	let xs = $state(S[start].xs);
	let os = $state(S[start].os);
	let tag = $state(S[start].tag);
	const next = () => { u = S[1].u; xs = S[1].xs; os = S[1].os; tag = S[1].tag; };

	// the server output around this instance, before hydration (the test reads it in hydrate mode)
	const o = typeof document === 'undefined' ? null : document.querySelector('output');
	const pre = { html: o ? o.parentNode.innerHTML : '', elements: o ? [...o.querySelectorAll('*')] : [] };
	export const api = { Self, hydrate, unmount, pre };
</script>

<svelte:head><meta data-gen="a" content={s} /></svelte:head>
<output><div data-v={s + '!'}><div data-v={s}>{s + '!'}</div></div></output>
<button onclick={next}>next</button>
