<script>
	import { hydrate, unmount } from 'svelte';
	import Self from './main.svelte';

	let { start = 0 } = $props();

	/** The values of the state variables in the two steps. */
	const S = [{ a: 0, b: 0, s: 'b>c', u: 'p&q', f: true, xs: [2, 1], os: [{ id: 2, t: 'a' }, { id: 1, t: 'k' }, { id: 4, t: '' }], tag: null }, { a: 4, b: 0, s: 'b>c', u: 'p&q', f: true, xs: [], os: [{ id: 2, t: 'a' }, { id: 1, t: 'k' }, { id: 4, t: '' }], tag: null }];
	let a = $state(S[start].a);
	let b = $state(S[start].b);
	let s = $state(S[start].s);
	let u = $state(S[start].u);
	let f = $state(S[start].f);
	let xs = $state(S[start].xs);
	let os = $state(S[start].os);
	let tag = $state(S[start].tag);
	const next = () => { a = S[1].a; xs = S[1].xs; };

	// the server output around this instance, before hydration (the test reads it in hydrate mode)
	const o = typeof document === 'undefined' ? null : document.querySelector('output');
	const pre = { html: o ? o.parentNode.innerHTML : '', elements: o ? [...o.querySelectorAll('*')] : [] };
	export const api = { Self, hydrate, unmount, pre };
</script>

<output><div><svelte:element this={tag} data-a={s}><span>{a > 4 ? 'big' : 'small'}</span></svelte:element></div></output>
<button onclick={next}>next</button>
