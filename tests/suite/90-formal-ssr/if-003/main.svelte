<script>
	import { hydrate, unmount } from 'svelte';
	import Self from './main.svelte';

	let { start = 0 } = $props();

	/** The values of the state variables in the two steps. */
	const S = [{ a: 8, b: 5, s: '', u: 'x y', f: true, xs: [4, 2], os: [{ id: 2, t: 'b>c' }], tag: 'div' }, { a: 1, b: 5, s: '', u: 'x y', f: false, xs: [1, 3], os: [{ id: 5, t: 'p&q' }, { id: 1, t: 'a' }, { id: 2, t: 'b>c' }], tag: 'div' }];
	let a = $state(S[start].a);
	let b = $state(S[start].b);
	let s = $state(S[start].s);
	let u = $state(S[start].u);
	let f = $state(S[start].f);
	let xs = $state(S[start].xs);
	let os = $state(S[start].os);
	let tag = $state(S[start].tag);
	const next = () => { a = S[1].a; f = S[1].f; xs = S[1].xs; os = S[1].os; };

	// the server output around this instance, before hydration (the test reads it in hydrate mode)
	const o = typeof document === 'undefined' ? null : document.querySelector('output');
	const pre = { html: o ? o.parentNode.innerHTML : '', elements: o ? [...o.querySelectorAll('*')] : [] };
	export const api = { Self, hydrate, unmount, pre };
</script>

<output><div>{#if f}{s + '!'}{:else}{s}{/if}</div></output>
<button onclick={next}>next</button>
