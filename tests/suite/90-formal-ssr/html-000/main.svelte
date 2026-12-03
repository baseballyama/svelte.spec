<script>
	import { hydrate, unmount } from 'svelte';
	import Self from './main.svelte';

	let { start = 0 } = $props();

	/** The values of the state variables in the two steps. */
	const S = [{ a: 1, b: 3, s: 'p&q', u: 'p&q', f: true, xs: [4, 1, 3], os: [{ id: 2, t: 'b>c' }, { id: 5, t: '' }, { id: 1, t: '' }, { id: 4, t: '' }], tag: 'span' }, { a: 1, b: 3, s: 'p&q', u: 'p&q', f: false, xs: [4, 1, 3], os: [{ id: 2, t: 'b>c' }, { id: 5, t: '' }, { id: 1, t: '' }, { id: 4, t: '' }], tag: 'span' }];
	let a = $state(S[start].a);
	let b = $state(S[start].b);
	let s = $state(S[start].s);
	let u = $state(S[start].u);
	let f = $state(S[start].f);
	let xs = $state(S[start].xs);
	let os = $state(S[start].os);
	let tag = $state(S[start].tag);
	const next = () => { f = S[1].f; };

	// the server output around this instance, before hydration (the test reads it in hydrate mode)
	const o = typeof document === 'undefined' ? null : document.querySelector('output');
	const pre = { html: o ? o.parentNode.innerHTML : '', elements: o ? [...o.querySelectorAll('*')] : [] };
	export const api = { Self, hydrate, unmount, pre };
</script>

<output><div>{@html f ? '<i>k</i>' : 'p q'}</div></output>
<button onclick={next}>next</button>
