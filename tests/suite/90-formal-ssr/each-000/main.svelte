<script>
	import { hydrate, unmount } from 'svelte';
	import Self from './main.svelte';

	let { start = 0 } = $props();

	/** The values of the state variables in the two steps. */
	const S = [{ a: 1, b: 6, s: '', u: null, f: false, xs: [], os: [{ id: 4, t: 'x y' }, { id: 5, t: 'a' }, { id: 3, t: 'a' }], tag: 'b' }, { a: 1, b: 0, s: '', u: null, f: true, xs: [], os: [{ id: 4, t: 'a' }, { id: 5, t: 'x y' }, { id: 3, t: 'a<b' }, { id: 1, t: 'b>c' }], tag: 'b' }];
	let a = $state(S[start].a);
	let b = $state(S[start].b);
	let s = $state(S[start].s);
	let u = $state(S[start].u);
	let f = $state(S[start].f);
	let xs = $state(S[start].xs);
	let os = $state(S[start].os);
	let tag = $state(S[start].tag);
	const next = () => { b = S[1].b; f = S[1].f; os = S[1].os; };

	// the server output around this instance, before hydration (the test reads it in hydrate mode)
	const o = typeof document === 'undefined' ? null : document.querySelector('output');
	const pre = { html: o ? o.parentNode.innerHTML : '', elements: o ? [...o.querySelectorAll('*')] : [] };
	export const api = { Self, hydrate, unmount, pre };
</script>

<output><ul>{#each os as o (o.id)}<li data-id={o.id}>{o.t}</li>{:else}<p>none</p>{/each}</ul></output>
<button onclick={next}>next</button>
