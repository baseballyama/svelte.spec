<svelte:options customElement={{ tag: 'x-props-host-noshadow', shadow: 'none' }} />

<script>
	const name = $host().localName;
	console.log('script', name);
</script>

<p>{$host().localName}</p>
