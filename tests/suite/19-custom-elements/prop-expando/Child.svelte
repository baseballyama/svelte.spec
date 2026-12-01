<svelte:options customElement="ce-t-prop-expando" />

<script>
	let { name = 'n', ...rest } = $props();
</script>

<p>{name} {JSON.stringify(rest)}</p>
