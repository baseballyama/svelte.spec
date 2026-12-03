<script>
	import { hydrate, unmount } from 'svelte';
	import Self from './main.svelte';

	let { start = 0 } = $props();

	/** The values of the state variables in the two steps. */
	const S = [{ a: 7, b: 3, s: 'x y', u: 'k', f: false, xs: [2, 5, 1, 3], os: [{ id: 5, t: 'k' }, { id: 1, t: 'k' }, { id: 2, t: 'k' }, { id: 4, t: '' }], tag: null }, { a: 7, b: 3, s: 'x y', u: 'k', f: true, xs: [2, 5, 1, 3], os: [{ id: 5, t: 'a' }, { id: 4, t: '' }, { id: 3, t: 'b>c' }, { id: 2, t: 'x y' }], tag: 'span' }];
	let a = $state(S[start].a);
	let b = $state(S[start].b);
	let s = $state(S[start].s);
	let u = $state(S[start].u);
	let f = $state(S[start].f);
	let xs = $state(S[start].xs);
	let os = $state(S[start].os);
	let tag = $state(S[start].tag);
	const next = () => { f = S[1].f; os = S[1].os; tag = S[1].tag; };

	// the server output around this instance, before hydration (the test reads it in hydrate mode)
	const o = typeof document === 'undefined' ? null : document.querySelector('output');
	const pre = { html: o ? o.parentNode.innerHTML : '', elements: o ? [...o.querySelectorAll('*')] : [] };
	export const api = { Self, hydrate, unmount, pre };
</script>

<output>{#snippet row(p)}<span>{p}</span>-{s}{/snippet}<div>{@render row(s)}{@render row(xs.length)}</div></output>
<button onclick={next}>next</button>
