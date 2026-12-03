<script>
	import { hydrate, unmount } from 'svelte';
	import Self from './main.svelte';

	let { start = 0 } = $props();

	/** The values of the state variables in the two steps. */
	const S = [{ a: 1, b: 0, s: 'a<b', u: null, f: true, xs: [3, 2, 5, 1], os: [{ id: 2, t: 'b>c' }], tag: null }, { a: 6, b: 0, s: 'a<b', u: null, f: true, xs: [3, 2, 5], os: [{ id: 2, t: 'b>c' }], tag: 'b' }];
	let a = $state(S[start].a);
	let b = $state(S[start].b);
	let s = $state(S[start].s);
	let u = $state(S[start].u);
	let f = $state(S[start].f);
	let xs = $state(S[start].xs);
	let os = $state(S[start].os);
	let tag = $state(S[start].tag);
	const next = () => { a = S[1].a; xs = S[1].xs; tag = S[1].tag; };

	// the server output around this instance, before hydration (the test reads it in hydrate mode)
	const o = typeof document === 'undefined' ? null : document.querySelector('output');
	const pre = { html: o ? o.parentNode.innerHTML : '', elements: o ? [...o.querySelectorAll('*')] : [] };
	export const api = { Self, hydrate, unmount, pre };
</script>

<output>{#snippet row(p)}<span>{p}</span>-{s}{/snippet}<div>{@render row(s + '!')}</div></output>
<button onclick={next}>next</button>
