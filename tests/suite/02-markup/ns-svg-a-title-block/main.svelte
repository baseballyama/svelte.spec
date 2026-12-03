<script>
	let show = $state(true);
</script>

<svg>
	{#if show}
		<a href="/docs"><text x="20" y="40">t</text></a>
	{/if}
	{#each [1] as i}
		<title>potato {i}</title>
	{/each}
</svg>
