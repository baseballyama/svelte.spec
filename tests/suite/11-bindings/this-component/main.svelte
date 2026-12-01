<script>
	import Child from './Child.svelte';
	let child = $state();
	let show = $state(true);
</script>

{#if show}
	<Child bind:this={child} />
{/if}
<button onclick={() => (show = false)}>hide</button>
<output>{child === null ? 'null' : child === undefined ? 'undefined' : child.greet() + ' ' + child.answer}</output>
