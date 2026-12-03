<script>
	import { hydrate, unmount } from 'svelte';
	import Self from './main.svelte';

	let { start = 0 } = $props();

	/** The values of the state variables in the two steps. */
	const S = [{ a: 7, b: 8, s: 'x y', u: 'k', f: true, xs: [3, 2, 5], os: [{ id: 3, t: '' }, { id: 1, t: '' }, { id: 4, t: 'a' }], tag: 'div' }, { a: 1, b: 8, s: 'x y', u: 'k', f: true, xs: [3, 2, 5], os: [{ id: 3, t: '' }, { id: 1, t: '' }, { id: 4, t: 'a' }], tag: 'div' }];
	let a = $state(S[start].a);
	let b = $state(S[start].b);
	let s = $state(S[start].s);
	let u = $state(S[start].u);
	let f = $state(S[start].f);
	let xs = $state(S[start].xs);
	let os = $state(S[start].os);
	let tag = $state(S[start].tag);
	const next = () => { a = S[1].a; };

	// the server output around this instance, before hydration (the test reads it in hydrate mode)
	const o = typeof document === 'undefined' ? null : document.querySelector('output');
	const pre = { html: o ? o.parentNode.innerHTML : '', elements: o ? [...o.querySelectorAll('*')] : [] };
	export const api = { Self, hydrate, unmount, pre };
</script>

<output><div title={f ? s : null} class={f ? 'on x' : 'off'} style:color={f ? 'red' : null}>{s + '!'}</div></output>
<button onclick={next}>next</button>
