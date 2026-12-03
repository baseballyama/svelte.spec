<script>
	import { hydrate, unmount } from 'svelte';
	import Self from './main.svelte';

	let { start = 0 } = $props();

	/** The values of the state variables in the two steps. */
	const S = [{ a: 6, b: 5, s: 'b>c', u: 'k', f: true, xs: [], os: [{ id: 5, t: 'k' }], tag: 'b' }, { a: 6, b: 5, s: '', u: 'k', f: true, xs: [], os: [{ id: 5, t: 'k' }], tag: 'b' }];
	let a = $state(S[start].a);
	let b = $state(S[start].b);
	let s = $state(S[start].s);
	let u = $state(S[start].u);
	let f = $state(S[start].f);
	let xs = $state(S[start].xs);
	let os = $state(S[start].os);
	let tag = $state(S[start].tag);
	const next = () => { s = S[1].s; };

	// the server output around this instance, before hydration (the test reads it in hydrate mode)
	const o = typeof document === 'undefined' ? null : document.querySelector('output');
	const pre = { html: o ? o.parentNode.innerHTML : '', elements: o ? [...o.querySelectorAll('*')] : [] };
	export const api = { Self, hydrate, unmount, pre };
</script>

<output><div title={s} data-x={'k'} class:big={b % 2 === 0} style="width: {a}px">x{a + 1}</div></output>
<button onclick={next}>next</button>
