<script>
	import { hydrate, unmount } from 'svelte';
	import Self from './main.svelte';

	let { start = 0 } = $props();

	/** The values of the state variables in the two steps. */
	const S = [{ a: 5, b: 1, s: 'b>c', u: '', f: false, xs: [], os: [{ id: 5, t: 'k' }, { id: 4, t: '' }, { id: 1, t: 'a<b' }], tag: 'b' }, { a: 5, b: 1, s: 'a', u: 'b>c', f: false, xs: [], os: [{ id: 5, t: 'k' }, { id: 4, t: '' }, { id: 1, t: 'a<b' }], tag: 'b' }];
	let a = $state(S[start].a);
	let b = $state(S[start].b);
	let s = $state(S[start].s);
	let u = $state(S[start].u);
	let f = $state(S[start].f);
	let xs = $state(S[start].xs);
	let os = $state(S[start].os);
	let tag = $state(S[start].tag);
	const next = () => { s = S[1].s; u = S[1].u; };

	// the server output around this instance, before hydration (the test reads it in hydrate mode)
	const o = typeof document === 'undefined' ? null : document.querySelector('output');
	const pre = { html: o ? o.parentNode.innerHTML : '', elements: o ? [...o.querySelectorAll('*')] : [] };
	export const api = { Self, hydrate, unmount, pre };
</script>

<output>{#snippet row(p)}<span>{p}</span>-{s}{/snippet}<div>{@render row(b)}{@render row(a + 1)}</div></output>
<button onclick={next}>next</button>
