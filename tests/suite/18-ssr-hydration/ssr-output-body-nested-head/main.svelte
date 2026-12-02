<script>
	import Child from './Child.svelte';
</script>

<svelte:head>
	<link rel="x" href="/root" />
</svelte:head>

<ul>
	{#if true}
		{#each [1, 2] as n}
			<Child {n} />
		{/each}
	{/if}
</ul>
