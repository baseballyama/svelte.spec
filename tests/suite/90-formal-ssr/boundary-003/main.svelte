<script>
	import { hydrate, unmount } from 'svelte';
	import Self from './main.svelte';

	let { start = 0 } = $props();

	/** The values of the state variables in the two steps. */
	const S = [{ a: 3, b: 9, s: 'a', u: null, f: true, xs: [3, 2, 1, 5], os: [{ id: 2, t: 'a' }, { id: 4, t: 'a' }], tag: null }, { a: 6, b: 9, s: '', u: null, f: true, xs: [3, 6, 8], os: [{ id: 2, t: 'a' }, { id: 4, t: 'a' }], tag: null }];
	let a = $state(S[start].a);
	let b = $state(S[start].b);
	let s = $state(S[start].s);
	let u = $state(S[start].u);
	let f = $state(S[start].f);
	let xs = $state(S[start].xs);
	let os = $state(S[start].os);
	let tag = $state(S[start].tag);
	const next = () => { a = S[1].a; s = S[1].s; xs = S[1].xs; };

	// the server output around this instance, before hydration (the test reads it in hydrate mode)
	const o = typeof document === 'undefined' ? null : document.querySelector('output');
	const pre = { html: o ? o.parentNode.innerHTML : '', elements: o ? [...o.querySelectorAll('*')] : [] };
	export const api = { Self, hydrate, unmount, pre };
</script>

<output><svelte:boundary><section><b>{b * 2}</b></section></svelte:boundary></output>
<button onclick={next}>next</button>
