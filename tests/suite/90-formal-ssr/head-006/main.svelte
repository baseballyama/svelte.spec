<script>
	import { hydrate, unmount } from 'svelte';
	import Self from './main.svelte';

	let { start = 0 } = $props();

	/** The values of the state variables in the two steps. */
	const S = [{ a: 9, b: 7, s: '', u: 'a', f: true, xs: [1, 2, 3, 4], os: [{ id: 4, t: 'x y' }, { id: 5, t: 'a' }, { id: 1, t: 'k' }, { id: 3, t: 'a<b' }], tag: 'b' }, { a: 5, b: 7, s: 'x y', u: null, f: true, xs: [], os: [{ id: 4, t: 'x y' }, { id: 5, t: 'a' }, { id: 1, t: 'k' }, { id: 3, t: 'a<b' }], tag: 'b' }];
	let a = $state(S[start].a);
	let b = $state(S[start].b);
	let s = $state(S[start].s);
	let u = $state(S[start].u);
	let f = $state(S[start].f);
	let xs = $state(S[start].xs);
	let os = $state(S[start].os);
	let tag = $state(S[start].tag);
	const next = () => { a = S[1].a; s = S[1].s; u = S[1].u; xs = S[1].xs; };

	// the server output around this instance, before hydration (the test reads it in hydrate mode)
	const o = typeof document === 'undefined' ? null : document.querySelector('output');
	const pre = { html: o ? o.parentNode.innerHTML : '', elements: o ? [...o.querySelectorAll('*')] : [] };
	export const api = { Self, hydrate, unmount, pre };
</script>

<svelte:head>{#if f}<meta data-gen="a" content={a > 4 ? 'big' : 'small'} /><meta data-gen="b" name={u} />{:else}<meta data-gen="c" />{/if}</svelte:head>
<output>{b % 2 === 0}</output>
<button onclick={next}>next</button>
