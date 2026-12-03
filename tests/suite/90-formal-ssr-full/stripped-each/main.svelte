<script>
	import { hydrate, unmount, flushSync } from 'svelte';
	import Self from './main.svelte';

	let { start = 0 } = $props();

	/** The values of the state variables in the two steps. */
	const S = [{ xs: [1, 2] }, { xs: [1, 2, 3] }];
	let xs = $state(S[start].xs);
	const next = () => { xs = S[1].xs; };

	// the server output, before hydration (the test reads it in hydrate mode)
	const o = typeof document === 'undefined' ? null : document.querySelector('output');
	const pre = o ? o.parentNode.innerHTML : '';
	export const api = { Self, hydrate, unmount, flushSync, pre };
</script>

<output><ul>{#each xs as x (x)}<li>{x}</li>{/each}</ul></output>
<button onclick={next}>next</button>
