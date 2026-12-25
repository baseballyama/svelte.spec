<script>
	import Child from './Child.svelte';
	const c = true;
	const list = [1];
	const promise = null;
</script>

<svelte:document />
<p>a</p>
{#if c}b{/if}
<svelte:document />
