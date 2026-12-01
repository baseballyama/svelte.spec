<svelte:options customElement="x-props-host-only" />

<script>
	const host = $host();
	console.log(host.localName);
</script>

<p>content</p>
