<script>
	import { hydrate, unmount } from 'svelte';
	import Self from './main.svelte';

	let { start = 0 } = $props();

	/** The values of the state variables in the two steps. */
	const S = [{ a: 5, b: 7, s: 'p&q', u: 'p&q', f: true, xs: [5, 4, 1, 2], os: [], tag: null }, { a: 5, b: 1, s: 'p&q', u: 'a', f: true, xs: [5, 4, 1, 2], os: [{ id: 3, t: 'p&q' }, { id: 1, t: 'p&q' }], tag: 'b' }];
	let a = $state(S[start].a);
	let b = $state(S[start].b);
	let s = $state(S[start].s);
	let u = $state(S[start].u);
	let f = $state(S[start].f);
	let xs = $state(S[start].xs);
	let os = $state(S[start].os);
	let tag = $state(S[start].tag);
	const next = () => { b = S[1].b; u = S[1].u; os = S[1].os; tag = S[1].tag; };

	// the server output around this instance, before hydration (the test reads it in hydrate mode)
	const o = typeof document === 'undefined' ? null : document.querySelector('output');
	const pre = { html: o ? o.parentNode.innerHTML : '', elements: o ? [...o.querySelectorAll('*')] : [] };
	export const api = { Self, hydrate, unmount, pre };
</script>

<svelte:head>{#if f}<meta data-gen="a" content={a > 4 ? 'big' : 'small'} />{:else}<meta data-gen="c" />{/if}</svelte:head>
<output><div><b>{b % 2 === 0}</b></div></output>
<button onclick={next}>next</button>
