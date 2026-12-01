<script>
	let items = $state([{ $state: 1 }]);
</script>

{#each items as { $state }}{$state}{/each}
{#each items as $effect}x{/each}
{#each items as [$derived]}x{/each}
{#each items as item, $state}{$state}{/each}
