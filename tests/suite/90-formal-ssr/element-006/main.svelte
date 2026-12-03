<script>
	import { hydrate, unmount } from 'svelte';
	import Self from './main.svelte';

	let { start = 0 } = $props();

	/** The values of the state variables in the two steps. */
	const S = [{ a: 2, b: 5, s: '', u: '', f: true, xs: [5], os: [{ id: 1, t: 'b>c' }, { id: 4, t: 'a' }, { id: 5, t: 'a' }, { id: 2, t: 'a' }], tag: 'b' }, { a: 2, b: 3, s: '', u: '', f: false, xs: [], os: [{ id: 1, t: 'b>c' }, { id: 4, t: 'a' }, { id: 5, t: 'a' }, { id: 2, t: 'a' }], tag: 'span' }];
	let a = $state(S[start].a);
	let b = $state(S[start].b);
	let s = $state(S[start].s);
	let u = $state(S[start].u);
	let f = $state(S[start].f);
	let xs = $state(S[start].xs);
	let os = $state(S[start].os);
	let tag = $state(S[start].tag);
	const next = () => { b = S[1].b; f = S[1].f; xs = S[1].xs; tag = S[1].tag; };

	// the server output around this instance, before hydration (the test reads it in hydrate mode)
	const o = typeof document === 'undefined' ? null : document.querySelector('output');
	const pre = { html: o ? o.parentNode.innerHTML : '', elements: o ? [...o.querySelectorAll('*')] : [] };
	export const api = { Self, hydrate, unmount, pre };
</script>

<output><div><svelte:element this={tag} data-a={a > 4 ? 'big' : 'small'}><i>{s}</i></svelte:element></div></output>
<button onclick={next}>next</button>
