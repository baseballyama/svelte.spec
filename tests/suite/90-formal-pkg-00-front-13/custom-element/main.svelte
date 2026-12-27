<svelte:options customElement="x-y" />

<script>
	let { a, ...rest } = $props();
</script>

<slot></slot>{a}{rest.b}
