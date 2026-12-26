<svelte:options customRenderer="./a.js" />
<script>
	import { enter } from './record.js';
	import Leaf from './Leaf.svelte';
	import Mid from './Mid.svelte';
	import { state } from './state.svelte.js';
	enter("component Root");
</script>
1<Leaf /><box><Mid />2</box>{#each Array(2)}<Leaf />{/each}{#key 0}{#if true}<Mid />{/if}{/key}{#if state.later}<row><Mid /></row>{/if}
