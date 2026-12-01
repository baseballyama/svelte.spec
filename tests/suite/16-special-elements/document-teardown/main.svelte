<script>
	import Child from './Child.svelte';
	let show = $state(true);
	let state = $state('none');
</script>

{#if show}<Child bind:state />{/if}
<button onclick={() => (show = false)}>hide</button>
<output>{state}</output>
