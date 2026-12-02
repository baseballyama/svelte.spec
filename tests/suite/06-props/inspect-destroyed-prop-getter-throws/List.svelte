<script>
	let { things } = $props();

	$inspect(things).with((type, value) => console.log(type, value.length));
</script>

<ul>
	{#each things as thing}
		<li>{thing.id}</li>
	{/each}
</ul>
