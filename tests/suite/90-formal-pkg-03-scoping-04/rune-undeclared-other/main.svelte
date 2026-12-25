<svelte:options customElement="x-scoping" />

<script>
	let { value = $bindable(1) } = $props();
	const element = () => $host();
	$inspect(value);
</script>

<p>{value} {element}</p>
