<svelte:options customElement="x-props-host-child" />

<script>
	let { label } = $props();
</script>

<p>{label} {typeof $host()}</p>
