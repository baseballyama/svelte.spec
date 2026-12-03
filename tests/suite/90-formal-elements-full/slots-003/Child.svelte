<svelte:options customElement={{ tag: 'ce-ff-sl-003' }} />

<script>
	let { ...rest } = $props();
</script>

<b>{'children' in rest}</b><slot name="b">fb</slot><slot>fd</slot>
