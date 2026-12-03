<script>
	import { hydrate, unmount } from 'svelte';
	import Self from './main.svelte';

	let { start = 0 } = $props();

	/** The values of the state variables in the two steps. */
	const S = [{ a: 5, b: 5, s: 'x y', u: null, f: false, xs: [5, 1], os: [{ id: 2, t: 'k' }, { id: 1, t: 'b>c' }], tag: 'span' }, { a: 5, b: 5, s: 'k', u: null, f: false, xs: [5, 1], os: [{ id: 4, t: 'a' }, { id: 5, t: 'b>c' }], tag: 'b' }];
	let a = $state(S[start].a);
	let b = $state(S[start].b);
	let s = $state(S[start].s);
	let u = $state(S[start].u);
	let f = $state(S[start].f);
	let xs = $state(S[start].xs);
	let os = $state(S[start].os);
	let tag = $state(S[start].tag);
	const next = () => { s = S[1].s; os = S[1].os; tag = S[1].tag; };

	// the server output around this instance, before hydration (the test reads it in hydrate mode)
	const o = typeof document === 'undefined' ? null : document.querySelector('output');
	const pre = { html: o ? o.parentNode.innerHTML : '', elements: o ? [...o.querySelectorAll('*')] : [] };
	export const api = { Self, hydrate, unmount, pre };
</script>

<output>{#snippet row(p)}<span>{p}</span>{/snippet}<div>{@render row(s)}</div></output>
<button onclick={next}>next</button>
