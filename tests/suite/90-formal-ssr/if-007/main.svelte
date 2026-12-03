<script>
	import { hydrate, unmount } from 'svelte';
	import Self from './main.svelte';

	let { start = 0 } = $props();

	/** The values of the state variables in the two steps. */
	const S = [{ a: 3, b: 0, s: 'a', u: 'b>c', f: true, xs: [3, 1, 2], os: [{ id: 4, t: 'p&q' }, { id: 1, t: 'x y' }, { id: 3, t: 'x y' }, { id: 2, t: 'a' }], tag: 'span' }, { a: 3, b: 2, s: 'x y', u: 'b>c', f: true, xs: [3, 4], os: [{ id: 4, t: 'p&q' }, { id: 1, t: 'x y' }, { id: 3, t: 'x y' }, { id: 2, t: 'a' }], tag: 'span' }];
	let a = $state(S[start].a);
	let b = $state(S[start].b);
	let s = $state(S[start].s);
	let u = $state(S[start].u);
	let f = $state(S[start].f);
	let xs = $state(S[start].xs);
	let os = $state(S[start].os);
	let tag = $state(S[start].tag);
	const next = () => { b = S[1].b; s = S[1].s; xs = S[1].xs; };

	// the server output around this instance, before hydration (the test reads it in hydrate mode)
	const o = typeof document === 'undefined' ? null : document.querySelector('output');
	const pre = { html: o ? o.parentNode.innerHTML : '', elements: o ? [...o.querySelectorAll('*')] : [] };
	export const api = { Self, hydrate, unmount, pre };
</script>

<output><div>{#if b % 2 === 0}{b % 2 === 0}{:else}y z{a > 4}{/if}</div></output>
<button onclick={next}>next</button>
