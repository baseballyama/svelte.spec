<svelte:options customElement="ce-t-unknown-attributes" />

<script>
	let { name, ...rest } = $props();
</script>

<p>{name} {JSON.stringify(rest)}</p>
