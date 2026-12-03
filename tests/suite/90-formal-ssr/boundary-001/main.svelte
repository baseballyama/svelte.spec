<script>
	import { hydrate, unmount } from 'svelte';
	import Self from './main.svelte';

	let { start = 0 } = $props();

	/** The values of the state variables in the two steps. */
	const S = [{ a: 1, b: 4, s: 'a<b', u: 'k', f: false, xs: [], os: [{ id: 1, t: 'a' }, { id: 2, t: 'b>c' }, { id: 5, t: 'x y' }, { id: 3, t: 'a' }], tag: 'span' }, { a: 4, b: 8, s: 'a<b', u: 'k', f: false, xs: [], os: [{ id: 1, t: 'a' }, { id: 2, t: 'b>c' }, { id: 5, t: 'x y' }, { id: 3, t: 'a' }], tag: 'span' }];
	let a = $state(S[start].a);
	let b = $state(S[start].b);
	let s = $state(S[start].s);
	let u = $state(S[start].u);
	let f = $state(S[start].f);
	let xs = $state(S[start].xs);
	let os = $state(S[start].os);
	let tag = $state(S[start].tag);
	const next = () => { a = S[1].a; b = S[1].b; };

	// the server output around this instance, before hydration (the test reads it in hydrate mode)
	const o = typeof document === 'undefined' ? null : document.querySelector('output');
	const pre = { html: o ? o.parentNode.innerHTML : '', elements: o ? [...o.querySelectorAll('*')] : [] };
	export const api = { Self, hydrate, unmount, pre };
</script>

<output><svelte:boundary><section>x{f}</section></svelte:boundary></output>
<button onclick={next}>next</button>
