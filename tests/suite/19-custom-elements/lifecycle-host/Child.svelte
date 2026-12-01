<svelte:options customElement="ce-t-lifecycle-host" />

<script>
	let { label = 'host' } = $props();
	const host = $host();
</script>

<p>{label} {host.localName} {host === $host()}</p>
