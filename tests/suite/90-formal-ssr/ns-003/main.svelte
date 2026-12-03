<script>
	import { hydrate, unmount } from 'svelte';
	import Self from './main.svelte';

	let { start = 0 } = $props();

	/** The values of the state variables in the two steps. */
	const S = [{ a: 2, b: 0, s: 'a', u: 'x y', f: true, xs: [], os: [], tag: 'span' }, { a: 2, b: 4, s: 'x y', u: 'x y', f: false, xs: [], os: [{ id: 2, t: 'k' }, { id: 3, t: 'x y' }, { id: 1, t: '' }], tag: 'span' }];
	let a = $state(S[start].a);
	let b = $state(S[start].b);
	let s = $state(S[start].s);
	let u = $state(S[start].u);
	let f = $state(S[start].f);
	let xs = $state(S[start].xs);
	let os = $state(S[start].os);
	let tag = $state(S[start].tag);
	const next = () => { b = S[1].b; s = S[1].s; f = S[1].f; os = S[1].os; };

	// the server output around this instance, before hydration (the test reads it in hydrate mode)
	const o = typeof document === 'undefined' ? null : document.querySelector('output');
	const pre = { html: o ? o.parentNode.innerHTML : '', elements: o ? [...o.querySelectorAll('*')] : [] };
	export const api = { Self, hydrate, unmount, pre };
</script>

<output><svg width={a + 10 + ''}><g fill={f ? 'red' : 'blue'}><circle r={a + ''}></circle></g><foreignObject><div>{s}</div></foreignObject><text>{s}</text></svg></output>
<button onclick={next}>next</button>
