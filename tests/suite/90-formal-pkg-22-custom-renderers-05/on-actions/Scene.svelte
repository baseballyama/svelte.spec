<svelte:options customRenderer="./a.js" />
<script>
	import { state } from './state.svelte.js';
	let h = $derived(state.h);
	let o = $derived(state.o);
	let f = $derived(state.f);
	let g = $derived(state.g);
	let xs = $derived(state.xs);
</script>
<box use:f onping={h} use:g></box>{#each xs as x (x)}<item {...o} use:f></item>{/each}
