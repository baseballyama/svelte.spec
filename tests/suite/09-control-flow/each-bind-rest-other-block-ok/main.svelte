<script>
	let items = $state([{ name: 'a' }]);
	let rest = $state({ v: 'x' });
</script>

{#each items as { name }}<input bind:value={rest.v} />{name}{/each}
{#each items as { ...rest }}{rest.name}{/each}
