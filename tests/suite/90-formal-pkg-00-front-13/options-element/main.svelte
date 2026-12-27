<svelte:options customElement="x-y" accessors immutable preserveWhitespace />

<script>
	let props = $props();
</script>

<slot></slot>{props.a}
