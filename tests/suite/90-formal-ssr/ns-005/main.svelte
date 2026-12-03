<script>
	import { hydrate, unmount } from 'svelte';
	import Self from './main.svelte';

	let { start = 0 } = $props();

	/** The values of the state variables in the two steps. */
	const S = [{ a: 4, b: 8, s: 'x y', u: null, f: true, xs: [2], os: [], tag: 'b' }, { a: 4, b: 8, s: 'x y', u: null, f: true, xs: [2, 6], os: [], tag: 'b' }];
	let a = $state(S[start].a);
	let b = $state(S[start].b);
	let s = $state(S[start].s);
	let u = $state(S[start].u);
	let f = $state(S[start].f);
	let xs = $state(S[start].xs);
	let os = $state(S[start].os);
	let tag = $state(S[start].tag);
	const next = () => { xs = S[1].xs; };

	// the server output around this instance, before hydration (the test reads it in hydrate mode)
	const o = typeof document === 'undefined' ? null : document.querySelector('output');
	const pre = { html: o ? o.parentNode.innerHTML : '', elements: o ? [...o.querySelectorAll('*')] : [] };
	export const api = { Self, hydrate, unmount, pre };
</script>

<output><svg width={a + 10 + ''}><g fill={f ? 'red' : 'blue'}><circle r={a + ''}></circle></g><foreignObject><div>{a % 3}</div></foreignObject></svg><math><mi>{a}</mi><mn>{b}</mn></math></output>
<button onclick={next}>next</button>
