<svelte:options customElement={{ tag: 'ce-ff-sl-004', shadow: 'none' }} />

<script>
	let { ...rest } = $props();
</script>

<b>{'children' in rest}</b><slot name="a">fa</slot><slot name="b" />
