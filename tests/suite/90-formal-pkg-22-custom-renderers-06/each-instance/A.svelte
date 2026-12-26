<svelte:options customRenderer="./a.js" />
<script>
	import { enter } from './record.js';
	import Dom from './Dom.svelte';
	enter("component A");
</script>
<Dom />{#each Array(2)}<row><Dom /></row>{/each}
