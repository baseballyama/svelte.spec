<script>
	import Child from './Child.svelte';
	let show = $state(true);
	let width = $state(0);
</script>

{#if show}<Child bind:width />{/if}
<button onclick={() => (show = false)}>hide</button>
<output>{width}</output>
