<script>
	import Child from './Child.svelte';
	let m = $state();
</script>

<Child bind:this={m} />
{#if m}<p>{typeof m.plain} {typeof m.counter}</p>{@render m.plain()}{@render m.counter()}{/if}
