<svelte:head>
	{#if true}
		<title>A</title>
	{/if}
	{#each [1] as _}
		<title>B</title>
	{/each}
	<title>C</title>
</svelte:head>
