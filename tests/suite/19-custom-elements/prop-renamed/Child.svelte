<svelte:options customElement="ce-t-prop-renamed" />

<script>
	let { foo: bar = 'e' } = $props();
</script>

<p>{bar}</p>
