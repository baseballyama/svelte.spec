<script>
	const never = new Promise(() => {});
	const settled = Promise.resolve(1);
	let element = $state();

	$effect(() => {
		if (element) console.log('bind ' + element.id);
	});
</script>

{#await settled then value}
	{#await never}
		<p id="outer" bind:this={element} {@attach (node) => console.log('attach ' + node.id)}>{value}</p>
		{#await never}<i>wait</i>{/await}
	{/await}
{/await}
