<script>
	import { hydrate, unmount } from 'svelte';
	import Self from './main.svelte';

	let { start = 0 } = $props();

	/** The values of the state variables in the two steps. */
	const S = [{ a: 4, b: 9, s: 'b>c', u: null, f: true, xs: [1, 5], os: [{ id: 4, t: 'k' }, { id: 3, t: 'b>c' }], tag: 'span' }, { a: 4, b: 9, s: 'k', u: null, f: false, xs: [1, 5], os: [{ id: 4, t: 'k' }, { id: 3, t: 'b>c' }], tag: 'div' }];
	let a = $state(S[start].a);
	let b = $state(S[start].b);
	let s = $state(S[start].s);
	let u = $state(S[start].u);
	let f = $state(S[start].f);
	let xs = $state(S[start].xs);
	let os = $state(S[start].os);
	let tag = $state(S[start].tag);
	const next = () => { s = S[1].s; f = S[1].f; tag = S[1].tag; };

	// the server output around this instance, before hydration (the test reads it in hydrate mode)
	const o = typeof document === 'undefined' ? null : document.querySelector('output');
	const pre = { html: o ? o.parentNode.innerHTML : '', elements: o ? [...o.querySelectorAll('*')] : [] };
	export const api = { Self, hydrate, unmount, pre };
</script>

<output><div><svelte:element this={tag} data-a={'k'}><div data-v={s}>w: {a > 4 ? 'big' : 'small'}</div></svelte:element></div></output>
<button onclick={next}>next</button>
