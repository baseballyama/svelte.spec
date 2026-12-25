<svelte:options customElement={{ tag: 'ce-t-observed-empty-string', props: { longName: { attribute: '' } } }} />

<script>
	let { longName } = $props();
</script>

{longName}
