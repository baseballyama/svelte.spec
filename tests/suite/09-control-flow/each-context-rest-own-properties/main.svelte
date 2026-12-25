<script>
	const settings = Object.create({ theme: 'dark' });
	settings.id = 1;
	settings.size = 12;
</script>

{#each [settings] as { id, ...rest }}
	<p>{Object.keys(rest).join()}</p>
{/each}
