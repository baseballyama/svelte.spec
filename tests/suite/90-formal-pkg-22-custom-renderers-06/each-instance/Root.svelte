<script>
	import { enter } from './record.js';
	import A from './A.svelte';
	enter("component Root");
</script>
{#each Array(3)}<li><A /></li>{/each}<A />
