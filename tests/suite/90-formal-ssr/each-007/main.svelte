<script>
	import { hydrate, unmount } from 'svelte';
	import Self from './main.svelte';

	let { start = 0 } = $props();

	/** The values of the state variables in the two steps. */
	const S = [{ a: 0, b: 8, s: 'k', u: '', f: true, xs: [2], os: [{ id: 5, t: 'p&q' }, { id: 1, t: 'p&q' }], tag: 'span' }, { a: 0, b: 8, s: 'k', u: '', f: true, xs: [2, 8], os: [{ id: 5, t: 'b>c' }, { id: 1, t: 'p&q' }, { id: 2, t: '' }, { id: 3, t: '' }], tag: 'span' }];
	let a = $state(S[start].a);
	let b = $state(S[start].b);
	let s = $state(S[start].s);
	let u = $state(S[start].u);
	let f = $state(S[start].f);
	let xs = $state(S[start].xs);
	let os = $state(S[start].os);
	let tag = $state(S[start].tag);
	const next = () => { xs = S[1].xs; os = S[1].os; };

	// the server output around this instance, before hydration (the test reads it in hydrate mode)
	const o = typeof document === 'undefined' ? null : document.querySelector('output');
	const pre = { html: o ? o.parentNode.innerHTML : '', elements: o ? [...o.querySelectorAll('*')] : [] };
	export const api = { Self, hydrate, unmount, pre };
</script>

<output><ul>{#each os as o (o.id)}<li data-id={o.id}>{o.t}</li>{/each}</ul></output>
<button onclick={next}>next</button>
