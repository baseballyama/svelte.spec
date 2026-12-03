<script>
	import { hydrate, unmount } from 'svelte';
	import Self from './main.svelte';

	let { start = 0 } = $props();

	/** The values of the state variables in the two steps. */
	const S = [{ a: 2, b: 7, s: 'a', u: null, f: true, xs: [5, 4], os: [{ id: 5, t: 'x y' }, { id: 1, t: 'b>c' }], tag: 'span' }, { a: 3, b: 1, s: 'a<b', u: null, f: true, xs: [5, 1, 3], os: [{ id: 5, t: 'b>c' }, { id: 2, t: '' }, { id: 4, t: 'a<b' }], tag: 'span' }];
	let a = $state(S[start].a);
	let b = $state(S[start].b);
	let s = $state(S[start].s);
	let u = $state(S[start].u);
	let f = $state(S[start].f);
	let xs = $state(S[start].xs);
	let os = $state(S[start].os);
	let tag = $state(S[start].tag);
	const next = () => { a = S[1].a; b = S[1].b; s = S[1].s; xs = S[1].xs; os = S[1].os; };

	// the server output around this instance, before hydration (the test reads it in hydrate mode)
	const o = typeof document === 'undefined' ? null : document.querySelector('output');
	const pre = { html: o ? o.parentNode.innerHTML : '', elements: o ? [...o.querySelectorAll('*')] : [] };
	export const api = { Self, hydrate, unmount, pre };
</script>

<output><ul>{#each os as o (o.id)}<li data-id={o.id}>{o.t}</li>{:else}<p>none</p>{/each}</ul></output>
<button onclick={next}>next</button>
