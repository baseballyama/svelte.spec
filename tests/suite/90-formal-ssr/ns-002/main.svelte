<script>
	import { hydrate, unmount } from 'svelte';
	import Self from './main.svelte';

	let { start = 0 } = $props();

	/** The values of the state variables in the two steps. */
	const S = [{ a: 6, b: 5, s: '', u: 'k', f: true, xs: [3], os: [{ id: 4, t: 'a<b' }, { id: 3, t: '' }, { id: 1, t: 'p&q' }, { id: 5, t: 'a<b' }], tag: null }, { a: 6, b: 2, s: '', u: 'a<b', f: true, xs: [2, 5], os: [{ id: 4, t: 'a<b' }, { id: 3, t: '' }, { id: 1, t: 'p&q' }, { id: 5, t: 'a<b' }], tag: 'b' }];
	let a = $state(S[start].a);
	let b = $state(S[start].b);
	let s = $state(S[start].s);
	let u = $state(S[start].u);
	let f = $state(S[start].f);
	let xs = $state(S[start].xs);
	let os = $state(S[start].os);
	let tag = $state(S[start].tag);
	const next = () => { b = S[1].b; u = S[1].u; xs = S[1].xs; tag = S[1].tag; };

	// the server output around this instance, before hydration (the test reads it in hydrate mode)
	const o = typeof document === 'undefined' ? null : document.querySelector('output');
	const pre = { html: o ? o.parentNode.innerHTML : '', elements: o ? [...o.querySelectorAll('*')] : [] };
	export const api = { Self, hydrate, unmount, pre };
</script>

<output><svg width={a + 10 + ''}><g fill={s}><circle r={a + ''}></circle></g><foreignObject><div>{f}</div></foreignObject><text>{s}</text></svg><math><mi>{s}</mi></math></output>
<button onclick={next}>next</button>
