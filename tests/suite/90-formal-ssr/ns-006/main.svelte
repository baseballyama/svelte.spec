<script>
	import { hydrate, unmount } from 'svelte';
	import Self from './main.svelte';

	let { start = 0 } = $props();

	/** The values of the state variables in the two steps. */
	const S = [{ a: 9, b: 1, s: 'a<b', u: 'b>c', f: false, xs: [5, 2, 4], os: [{ id: 2, t: 'x y' }], tag: 'b' }, { a: 7, b: 1, s: 'a<b', u: 'b>c', f: true, xs: [2, 4], os: [{ id: 2, t: 'x y' }], tag: 'b' }];
	let a = $state(S[start].a);
	let b = $state(S[start].b);
	let s = $state(S[start].s);
	let u = $state(S[start].u);
	let f = $state(S[start].f);
	let xs = $state(S[start].xs);
	let os = $state(S[start].os);
	let tag = $state(S[start].tag);
	const next = () => { a = S[1].a; f = S[1].f; xs = S[1].xs; };

	// the server output around this instance, before hydration (the test reads it in hydrate mode)
	const o = typeof document === 'undefined' ? null : document.querySelector('output');
	const pre = { html: o ? o.parentNode.innerHTML : '', elements: o ? [...o.querySelectorAll('*')] : [] };
	export const api = { Self, hydrate, unmount, pre };
</script>

<output><svg width={a + 10 + ''}><g fill={s}><circle r={a + ''}></circle></g><text>{s}</text></svg></output>
<button onclick={next}>next</button>
