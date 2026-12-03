<script>
	import { hydrate, unmount, flushSync } from 'svelte';
	import Self from './main.svelte';

	let { start = 0 } = $props();

	/** The values of the state variables in the two steps. */
	const S = [{ c: 'm1' }, { c: 'm2' }];
	let c = $state(S[start].c);
	const next = () => { c = S[1].c; };

	// the server output, before hydration (the test reads it in hydrate mode)
	const o = typeof document === 'undefined' ? null : document.querySelector('output');
	const pre = o ? o.parentNode.innerHTML : '';
	export const api = { Self, hydrate, unmount, flushSync, pre };
</script>

<svelte:head><meta name="gen" content={c} /></svelte:head>
<output><p>{c}</p></output>
<button onclick={next}>next</button>
