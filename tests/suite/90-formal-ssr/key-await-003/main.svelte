<script>
	import { hydrate, unmount } from 'svelte';
	import Self from './main.svelte';

	let { start = 0 } = $props();

	/** The values of the state variables in the two steps. */
	const S = [{ a: 8, b: 6, s: 'k', u: 'b>c', f: false, xs: [2, 4], os: [{ id: 3, t: '' }], tag: 'div' }, { a: 3, b: 6, s: 'k', u: 'x y', f: false, xs: [2, 4], os: [{ id: 2, t: '' }, { id: 5, t: 'k' }], tag: 'div' }];
	let a = $state(S[start].a);
	let b = $state(S[start].b);
	let s = $state(S[start].s);
	let u = $state(S[start].u);
	let f = $state(S[start].f);
	let xs = $state(S[start].xs);
	let os = $state(S[start].os);
	let tag = $state(S[start].tag);
	const next = () => { a = S[1].a; u = S[1].u; os = S[1].os; };

	// the server output around this instance, before hydration (the test reads it in hydrate mode)
	const o = typeof document === 'undefined' ? null : document.querySelector('output');
	const pre = { html: o ? o.parentNode.innerHTML : '', elements: o ? [...o.querySelectorAll('*')] : [] };
	export const api = { Self, hydrate, unmount, pre };
</script>

<output><div>{#await s then v}<span>{v + ''}</span>{/await}</div></output>
<button onclick={next}>next</button>
