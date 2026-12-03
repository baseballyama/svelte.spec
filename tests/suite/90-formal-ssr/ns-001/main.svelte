<script>
	import { hydrate, unmount } from 'svelte';
	import Self from './main.svelte';

	let { start = 0 } = $props();

	/** The values of the state variables in the two steps. */
	const S = [{ a: 7, b: 4, s: 'p&q', u: '', f: true, xs: [5, 1, 3, 2], os: [{ id: 4, t: 'p&q' }], tag: 'span' }, { a: 7, b: 4, s: 'x y', u: '', f: true, xs: [2, 1, 4, 3], os: [{ id: 4, t: 'p&q' }], tag: 'span' }];
	let a = $state(S[start].a);
	let b = $state(S[start].b);
	let s = $state(S[start].s);
	let u = $state(S[start].u);
	let f = $state(S[start].f);
	let xs = $state(S[start].xs);
	let os = $state(S[start].os);
	let tag = $state(S[start].tag);
	const next = () => { s = S[1].s; xs = S[1].xs; };

	// the server output around this instance, before hydration (the test reads it in hydrate mode)
	const o = typeof document === 'undefined' ? null : document.querySelector('output');
	const pre = { html: o ? o.parentNode.innerHTML : '', elements: o ? [...o.querySelectorAll('*')] : [] };
	export const api = { Self, hydrate, unmount, pre };
</script>

<output><svg width={a + 10 + ''}><g fill={f ? 'red' : 'blue'}><circle r={a + ''}></circle></g><text>{s}</text></svg><math><mi>{s}</mi><mn>{b}</mn></math></output>
<button onclick={next}>next</button>
