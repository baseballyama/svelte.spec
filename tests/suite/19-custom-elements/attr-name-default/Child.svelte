<svelte:options customElement="ce-t-attr-name-default" />

<script>
	let { camelProp } = $props();
</script>

<p>{camelProp}</p>
