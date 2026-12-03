<script>
	import { hydrate, unmount } from 'svelte';
	import Self from './main.svelte';

	let { start = 0 } = $props();

	/** The values of the state variables in the two steps. */
	const S = [{ a: 1, b: 0, s: 'x y', u: null, f: false, xs: [4, 2, 5, 3], os: [], tag: 'div' }, { a: 1, b: 0, s: 'x y', u: 'a', f: false, xs: [4, 2, 5, 3], os: [{ id: 5, t: 'x y' }, { id: 4, t: 'a' }], tag: 'div' }];
	let a = $state(S[start].a);
	let b = $state(S[start].b);
	let s = $state(S[start].s);
	let u = $state(S[start].u);
	let f = $state(S[start].f);
	let xs = $state(S[start].xs);
	let os = $state(S[start].os);
	let tag = $state(S[start].tag);
	const next = () => { u = S[1].u; os = S[1].os; };

	// the server output around this instance, before hydration (the test reads it in hydrate mode)
	const o = typeof document === 'undefined' ? null : document.querySelector('output');
	const pre = { html: o ? o.parentNode.innerHTML : '', elements: o ? [...o.querySelectorAll('*')] : [] };
	export const api = { Self, hydrate, unmount, pre };
</script>

<output><x-box data-a={s} data-n={b * 2}><div><b>{b * 2}</b></div></x-box></output>
<button onclick={next}>next</button>
