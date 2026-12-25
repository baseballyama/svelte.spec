<script>
	import Child from './Child.svelte';
	const c = true;
	const list = [1];
	const promise = null;
</script>

<svelte:head />
<p>a</p>
{#if c}b{/if}
<svelte:head />
