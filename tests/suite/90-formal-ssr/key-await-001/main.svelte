<script>
	import { hydrate, unmount } from 'svelte';
	import Self from './main.svelte';

	let { start = 0 } = $props();

	/** The values of the state variables in the two steps. */
	const S = [{ a: 7, b: 5, s: '', u: 'b>c', f: false, xs: [1, 5], os: [{ id: 4, t: 'a' }, { id: 2, t: 'a' }, { id: 1, t: 'a' }, { id: 5, t: 'a' }], tag: 'span' }, { a: 7, b: 5, s: '', u: 'b>c', f: true, xs: [1, 8], os: [{ id: 1, t: 'k' }], tag: 'b' }];
	let a = $state(S[start].a);
	let b = $state(S[start].b);
	let s = $state(S[start].s);
	let u = $state(S[start].u);
	let f = $state(S[start].f);
	let xs = $state(S[start].xs);
	let os = $state(S[start].os);
	let tag = $state(S[start].tag);
	const next = () => { f = S[1].f; xs = S[1].xs; os = S[1].os; tag = S[1].tag; };

	// the server output around this instance, before hydration (the test reads it in hydrate mode)
	const o = typeof document === 'undefined' ? null : document.querySelector('output');
	const pre = { html: o ? o.parentNode.innerHTML : '', elements: o ? [...o.querySelectorAll('*')] : [] };
	export const api = { Self, hydrate, unmount, pre };
</script>

<output><div>{#key a}x{a % 3}{/key}</div></output>
<button onclick={next}>next</button>
