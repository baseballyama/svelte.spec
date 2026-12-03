<script>
	import { hydrate, unmount } from 'svelte';
	import Self from './main.svelte';

	let { start = 0 } = $props();

	/** The values of the state variables in the two steps. */
	const S = [{ a: 9, b: 9, s: 'x y', u: 'b>c', f: true, xs: [4], os: [{ id: 1, t: 'b>c' }, { id: 5, t: '' }], tag: null }, { a: 9, b: 9, s: 'x y', u: 'b>c', f: true, xs: [4, 8, 6], os: [{ id: 1, t: 'b>c' }, { id: 5, t: '' }], tag: 'div' }];
	let a = $state(S[start].a);
	let b = $state(S[start].b);
	let s = $state(S[start].s);
	let u = $state(S[start].u);
	let f = $state(S[start].f);
	let xs = $state(S[start].xs);
	let os = $state(S[start].os);
	let tag = $state(S[start].tag);
	const next = () => { xs = S[1].xs; tag = S[1].tag; };

	// the server output around this instance, before hydration (the test reads it in hydrate mode)
	const o = typeof document === 'undefined' ? null : document.querySelector('output');
	const pre = { html: o ? o.parentNode.innerHTML : '', elements: o ? [...o.querySelectorAll('*')] : [] };
	export const api = { Self, hydrate, unmount, pre };
</script>

<output><ul>{#each os as o, i}<li data-id={o.id}>{o.t}</li>{:else}<p>none</p>{/each}</ul></output>
<button onclick={next}>next</button>
