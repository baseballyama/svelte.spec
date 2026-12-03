<script>
	import { hydrate, unmount } from 'svelte';
	import Self from './main.svelte';

	let { start = 0 } = $props();

	/** The values of the state variables in the two steps. */
	const S = [{ a: 3, b: 8, s: '', u: null, f: false, xs: [], os: [{ id: 4, t: 'x y' }, { id: 5, t: 'a<b' }], tag: null }, { a: 3, b: 3, s: '', u: null, f: false, xs: [], os: [{ id: 4, t: 'x y' }, { id: 5, t: 'a<b' }], tag: 'div' }];
	let a = $state(S[start].a);
	let b = $state(S[start].b);
	let s = $state(S[start].s);
	let u = $state(S[start].u);
	let f = $state(S[start].f);
	let xs = $state(S[start].xs);
	let os = $state(S[start].os);
	let tag = $state(S[start].tag);
	const next = () => { b = S[1].b; tag = S[1].tag; };

	// the server output around this instance, before hydration (the test reads it in hydrate mode)
	const o = typeof document === 'undefined' ? null : document.querySelector('output');
	const pre = { html: o ? o.parentNode.innerHTML : '', elements: o ? [...o.querySelectorAll('*')] : [] };
	export const api = { Self, hydrate, unmount, pre };
</script>

<output><ul>{#each os as o (o.id)}<li data-id={o.id}>{o.t}</li>{/each}</ul></output>
<button onclick={next}>next</button>
