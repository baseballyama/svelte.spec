<script>
	import { hydrate, unmount } from 'svelte';
	import Self from './main.svelte';

	let { start = 0 } = $props();

	/** The values of the state variables in the two steps. */
	const S = [{ a: 3, b: 2, s: 'b>c', u: 'k', f: true, xs: [4, 1, 5, 2], os: [{ id: 1, t: 'a' }, { id: 2, t: 'k' }], tag: 'div' }, { a: 3, b: 1, s: 'b>c', u: 'k', f: true, xs: [7, 8], os: [{ id: 1, t: 'a' }, { id: 2, t: 'k' }], tag: 'span' }];
	let a = $state(S[start].a);
	let b = $state(S[start].b);
	let s = $state(S[start].s);
	let u = $state(S[start].u);
	let f = $state(S[start].f);
	let xs = $state(S[start].xs);
	let os = $state(S[start].os);
	let tag = $state(S[start].tag);
	const next = () => { b = S[1].b; xs = S[1].xs; tag = S[1].tag; };

	// the server output around this instance, before hydration (the test reads it in hydrate mode)
	const o = typeof document === 'undefined' ? null : document.querySelector('output');
	const pre = { html: o ? o.parentNode.innerHTML : '', elements: o ? [...o.querySelectorAll('*')] : [] };
	export const api = { Self, hydrate, unmount, pre };
</script>

<output><svelte:boundary><section>{a > 4 ? 'big' : 'small'}</section></svelte:boundary></output>
<button onclick={next}>next</button>
