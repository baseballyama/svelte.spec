<script>
	let svg = $state('svg');
	let path = $state('path');
	const icon = [['path', { d: 'M0 0' }]];
</script>

<svelte:element this={svg} xmlns="http://www.w3.org/2000/svg">
	<svelte:element this={path} />
</svelte:element>

<svg>
	{#each icon as [tag, attrs]}
		<svelte:element this={tag} {...attrs} />
	{/each}
	<svelte:element this={'g'}>
		<foreignObject>
			{#if true}<svelte:element this={'span'}>ok</svelte:element>{/if}
		</foreignObject>
	</svelte:element>
</svg>
