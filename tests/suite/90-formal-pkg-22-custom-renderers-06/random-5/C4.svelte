<svelte:options customRenderer="./a.js" />
<script>
	import { enter } from './record.js';
	let { children, p } = $props();
	enter("component C4");
</script>
<cell>{@render children?.()}<cell>{#if true}x{@render children?.()}{@render children?.()}{/if}<box>{@render children?.()}{@render p?.()}y</box></cell>{#each Array(2)}{@render p?.()}<cell>{@render children?.()}{@render p?.()}</cell>{/each}</cell>{#each Array(2)}{@render p?.()}{/each}
