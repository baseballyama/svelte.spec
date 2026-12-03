<script>
	import { hydrate, unmount } from 'svelte';
	import Self from './main.svelte';

	let { start = 0 } = $props();

	/** The values of the state variables in the two steps. */
	const S = [{ u: 'until-found', w: 'until-found', f: true }, { u: 'until-found', w: 'until-found', f: true }];
	let u = $state(S[start].u);
	let w = $state(S[start].w);
	let f = $state(S[start].f);
	const next = () => {};

	// the server output around this instance, before hydration (the test reads it in hydrate mode)
	const o = typeof document === 'undefined' ? null : document.querySelector('output');
	const pre = { html: o ? o.parentNode.innerHTML : '', elements: o ? [...o.querySelectorAll('*')] : [] };
	export const api = { Self, hydrate, unmount, pre };
</script>

<output><input disabled={u} required={w} readonly={f ? 'a' : null} hidden={u} Title={w} /></output>
<button onclick={next}>next</button>
