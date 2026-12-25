<script>
	const settings = Object.create({ theme: 'dark' });
	settings.id = 1;
	settings.size = 12;
</script>

{#snippet show({ id, ...rest })}
	<p>{Object.keys(rest).join()}</p>
{/snippet}

{@render show(settings)}
