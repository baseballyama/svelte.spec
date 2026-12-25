<script>
	let x = 1, v = 1, w = 2;
	let list = [{ a: 1, b: [1, 2, 3] }];
	let p = Promise.resolve(1);
</script>

{#each [1] as $effect}a{/each}
{#each [{}] as { $state }}a{/each}
{#each [[1]] as [$derived]}a{/each}
{#each [1] as state, derived}{state}{derived}{/each}
