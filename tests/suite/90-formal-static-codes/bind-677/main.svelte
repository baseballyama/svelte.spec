<script>
	let { x } = $props();
	let v = $state();
	import Comp from './Comp.svelte';
</script>

{#each [[1]] as [a, ...rest]}<input bind:value={rest}>{/each}
