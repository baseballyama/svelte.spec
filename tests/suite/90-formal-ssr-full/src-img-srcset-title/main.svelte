<script>
	import { hydrate, unmount, flushSync } from 'svelte';
	import Self from './main.svelte';

	let { start = 0 } = $props();

	/** The values of the state variables in the three steps. */
	const S = [{ u: 'a.png 1x', w: 'x' }, { u: 'b.png 1x', w: 'x' }, { u: 'b.png 1x', w: 'z' }];
	let u = $state(S[start].u);
	let w = $state(S[start].w);

	// the server output, before hydration (the test reads it in hydrate mode)
	const o = typeof document === 'undefined' ? null : document.querySelector('output');
	const pre = o ? o.parentNode.innerHTML : '';
	export const api = { Self, hydrate, unmount, flushSync, pre };
</script>

<output><img srcset={u} title={w} /></output>
<button onclick={() => ((u = S[2].u), (w = S[2].w))}>next</button>
