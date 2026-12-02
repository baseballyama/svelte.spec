<script>
	import Child from './Child.svelte';
	let { value } = $props();
</script>

<p>before</p>
{#if true}
	{#each [1] as _}
		<Child {value} />
	{/each}
{/if}
