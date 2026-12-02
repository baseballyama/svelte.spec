<svelte:options customElement="x-props-host-template" />

<script>
	console.log('script', $host().localName);

	$effect(() => {
		console.log('effect', $host().localName);
	});
</script>

<p>{$host().localName}</p>
