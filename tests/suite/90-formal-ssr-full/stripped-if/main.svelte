<script>
	import { hydrate, unmount, flushSync } from 'svelte';
	import Self from './main.svelte';

	let { start = 0 } = $props();

	/** The values of the state variables in the two steps. */
	const S = [{ f: true, n: 1 }, { f: false, n: 2 }];
	let f = $state(S[start].f);
	let n = $state(S[start].n);
	const next = () => { f = S[1].f; n = S[1].n; };

	// the server output, before hydration (the test reads it in hydrate mode)
	const o = typeof document === 'undefined' ? null : document.querySelector('output');
	const pre = o ? o.parentNode.innerHTML : '';
	export const api = { Self, hydrate, unmount, flushSync, pre };
</script>

<output>{#if f}<p>yes {n}</p>{:else}<p>no</p>{/if}</output>
<button onclick={next}>next</button>
