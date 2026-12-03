<svelte:options customElement={{ tag: 'ce-ff-sl-005', shadow: 'none' }} />

<script>
	let { ...rest } = $props();
</script>

<b>{'children' in rest}</b><slot name="b">fb</slot>
