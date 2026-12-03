<script>
	import { hydrate, unmount } from 'svelte';
	import Self from './main.svelte';

	let { start = 0 } = $props();

	/** The values of the state variables in the two steps. */
	const S = [{ u: 'no', w: 'no', f: false }, { u: 'no', w: 'no', f: true }];
	let u = $state(S[start].u);
	let w = $state(S[start].w);
	let f = $state(S[start].f);
	const next = () => { f = S[1].f; };

	// the server output around this instance, before hydration (the test reads it in hydrate mode)
	const o = typeof document === 'undefined' ? null : document.querySelector('output');
	const pre = { html: o ? o.parentNode.innerHTML : '', elements: o ? [...o.querySelectorAll('*')] : [] };
	export const api = { Self, hydrate, unmount, pre };
</script>

<output><details open={u} hidden={w}>{u}</details></output>
<button onclick={next}>next</button>
