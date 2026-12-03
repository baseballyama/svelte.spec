<svelte:options customElement={{ tag: 'ce-t-prop-set-after-removed', props: { flag: { type: 'Boolean', reflect: true } } }} />

<script>
	let { flag = true } = $props();
</script>

<p>{flag}</p>
