<script>
	import { hydrate, unmount } from 'svelte';
	import Self from './main.svelte';

	let { start = 0 } = $props();

	/** The values of the state variables in the two steps. */
	const S = [{ a: 7, b: 7, s: 'k', u: '', f: false, xs: [2, 4, 1, 5], os: [{ id: 2, t: 'a<b' }, { id: 3, t: 'k' }, { id: 5, t: 'a' }, { id: 1, t: 'p&q' }], tag: 'b' }, { a: 7, b: 7, s: 'a<b', u: '', f: true, xs: [5, 2], os: [{ id: 2, t: 'x y' }], tag: null }];
	let a = $state(S[start].a);
	let b = $state(S[start].b);
	let s = $state(S[start].s);
	let u = $state(S[start].u);
	let f = $state(S[start].f);
	let xs = $state(S[start].xs);
	let os = $state(S[start].os);
	let tag = $state(S[start].tag);
	const next = () => { s = S[1].s; f = S[1].f; xs = S[1].xs; os = S[1].os; tag = S[1].tag; };

	// the server output around this instance, before hydration (the test reads it in hydrate mode)
	const o = typeof document === 'undefined' ? null : document.querySelector('output');
	const pre = { html: o ? o.parentNode.innerHTML : '', elements: o ? [...o.querySelectorAll('*')] : [] };
	export const api = { Self, hydrate, unmount, pre };
</script>

<svelte:head>{#if f}<meta data-gen="a" content={s} />{:else}<meta data-gen="c" />{/if}</svelte:head>
<output>{xs.length}</output>
<button onclick={next}>next</button>
