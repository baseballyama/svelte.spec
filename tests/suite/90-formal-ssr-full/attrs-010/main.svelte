<script>
	import { hydrate, unmount } from 'svelte';
	import Self from './main.svelte';

	let { start = 0 } = $props();

	/** The values of the state variables in the two steps. */
	const S = [{ u: 'no', w: null, f: true }, { u: 'no', w: 'x y', f: true }];
	let u = $state(S[start].u);
	let w = $state(S[start].w);
	let f = $state(S[start].f);
	const next = () => { w = S[1].w; };

	// the server output around this instance, before hydration (the test reads it in hydrate mode)
	const o = typeof document === 'undefined' ? null : document.querySelector('output');
	const pre = { html: o ? o.parentNode.innerHTML : '', elements: o ? [...o.querySelectorAll('*')] : [] };
	export const api = { Self, hydrate, unmount, pre };
</script>

<output><div hidden="until-found" translate={f ? 'no' : 'yes'}>{u}</div></output>
<button onclick={next}>next</button>
