<script>
	import { hydrate, unmount } from 'svelte';
	import Self from './main.svelte';

	let { start = 0 } = $props();

	/** The values of the state variables in the two steps. */
	const S = [{ a: 4, b: 9, s: 'a', u: '', f: true, xs: [5, 1], os: [{ id: 3, t: 'p&q' }], tag: 'b' }, { a: 4, b: 9, s: 'a', u: '', f: true, xs: [5, 1], os: [{ id: 3, t: 'a' }, { id: 2, t: 'a<b' }], tag: 'div' }];
	let a = $state(S[start].a);
	let b = $state(S[start].b);
	let s = $state(S[start].s);
	let u = $state(S[start].u);
	let f = $state(S[start].f);
	let xs = $state(S[start].xs);
	let os = $state(S[start].os);
	let tag = $state(S[start].tag);
	const next = () => { os = S[1].os; tag = S[1].tag; };

	// the server output around this instance, before hydration (the test reads it in hydrate mode)
	const o = typeof document === 'undefined' ? null : document.querySelector('output');
	const pre = { html: o ? o.parentNode.innerHTML : '', elements: o ? [...o.querySelectorAll('*')] : [] };
	export const api = { Self, hydrate, unmount, pre };
</script>

<output><div>{#if f}<div data-v={b}><div data-v={s}>{b}</div></div>{:else if a > 4}<i>{a}</i>{:else}<div data-v={'k'}>{b * 2}</div>{/if}</div></output>
<button onclick={next}>next</button>
