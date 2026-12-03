<script>
	import { hydrate, unmount } from 'svelte';
	import Self from './main.svelte';

	let { start = 0 } = $props();

	/** The values of the state variables in the two steps. */
	const S = [{ a: 6, b: 3, s: 'a<b', u: 'p&q', f: true, xs: [1, 5, 2, 4], os: [{ id: 1, t: 'k' }, { id: 5, t: 'x y' }, { id: 2, t: 'a<b' }], tag: 'span' }, { a: 5, b: 3, s: 'a<b', u: 'p&q', f: false, xs: [5, 1, 4], os: [{ id: 1, t: 'k' }, { id: 5, t: 'x y' }, { id: 2, t: 'a<b' }], tag: 'span' }];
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

<output><x-box data-a={s}><div>x{f}</div></x-box></output>
<button onclick={next}>next</button>
