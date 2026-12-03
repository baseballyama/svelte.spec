<script>
	import { hydrate, unmount } from 'svelte';
	import Self from './main.svelte';

	let { start = 0 } = $props();

	/** The values of the state variables in the two steps. */
	const S = [{ a: 0, b: 9, s: 'x y', u: '', f: true, xs: [], os: [{ id: 1, t: 'k' }, { id: 2, t: 'b>c' }], tag: 'b' }, { a: 0, b: 2, s: 'x y', u: 'k', f: false, xs: [], os: [{ id: 2, t: '' }], tag: 'b' }];
	let a = $state(S[start].a);
	let b = $state(S[start].b);
	let s = $state(S[start].s);
	let u = $state(S[start].u);
	let f = $state(S[start].f);
	let xs = $state(S[start].xs);
	let os = $state(S[start].os);
	let tag = $state(S[start].tag);
	const next = () => { b = S[1].b; u = S[1].u; f = S[1].f; os = S[1].os; };

	// the server output around this instance, before hydration (the test reads it in hydrate mode)
	const o = typeof document === 'undefined' ? null : document.querySelector('output');
	const pre = { html: o ? o.parentNode.innerHTML : '', elements: o ? [...o.querySelectorAll('*')] : [] };
	export const api = { Self, hydrate, unmount, pre };
</script>

<output><div>{#if !f}<b>{xs.length}</b>{:else}y z{'k'}{/if}</div></output>
<button onclick={next}>next</button>
