<script>
	import Child from './Child.svelte';
	const c = true;
	const list = [1];
	const promise = null;
</script>

<svelte:window />
<p>a</p>
{#if c}b{/if}
<svelte:window />
