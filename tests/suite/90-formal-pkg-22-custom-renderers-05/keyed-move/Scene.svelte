<svelte:options customRenderer="./a.js" />
<script>
	import { state } from './state.svelte.js';
	let xs = $derived(state.xs);
</script>
{#each xs as x (x.id)}<item onping={x.f} {...x.o}></item><item onpong={x.f}></item>{/each}
