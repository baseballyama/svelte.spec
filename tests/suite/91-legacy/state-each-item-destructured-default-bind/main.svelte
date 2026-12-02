<script>
	let animals = [{ name: 'cat', legs: 4 }, { name: 'bird' }];
</script>

{#each animals as { name, legs = 2 }}
	<input bind:value={name} />
	<span>{legs}</span>
{/each}
<p>{animals.map((a) => a.name).join(',')}</p>
