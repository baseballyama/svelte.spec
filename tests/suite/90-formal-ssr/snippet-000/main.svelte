<script>
	import { hydrate, unmount } from 'svelte';
	import Self from './main.svelte';

	let { start = 0 } = $props();

	/** The values of the state variables in the two steps. */
	const S = [{ a: 6, b: 3, s: 'x y', u: null, f: true, xs: [1, 2, 4, 5], os: [{ id: 2, t: 'a' }, { id: 3, t: 'a' }, { id: 5, t: 'a' }], tag: 'span' }, { a: 6, b: 5, s: 'a', u: null, f: true, xs: [], os: [], tag: 'span' }];
	let a = $state(S[start].a);
	let b = $state(S[start].b);
	let s = $state(S[start].s);
	let u = $state(S[start].u);
	let f = $state(S[start].f);
	let xs = $state(S[start].xs);
	let os = $state(S[start].os);
	let tag = $state(S[start].tag);
	const next = () => { b = S[1].b; s = S[1].s; xs = S[1].xs; os = S[1].os; };

	// the server output around this instance, before hydration (the test reads it in hydrate mode)
	const o = typeof document === 'undefined' ? null : document.querySelector('output');
	const pre = { html: o ? o.parentNode.innerHTML : '', elements: o ? [...o.querySelectorAll('*')] : [] };
	export const api = { Self, hydrate, unmount, pre };
</script>

<output>{#snippet row(p)}<span>{p}</span>{/snippet}<div>{@render row(xs.length)}{@render row(b)}</div></output>
<button onclick={next}>next</button>
