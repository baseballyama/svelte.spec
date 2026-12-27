<script>
	import { flip } from 'svelte/animate';
</script>

{#each [1] as x}<p animate:flip>{x}</p>{/each}