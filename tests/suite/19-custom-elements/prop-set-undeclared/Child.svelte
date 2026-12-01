<svelte:options customElement={{ tag: 'ce-t-prop-set-undeclared', props: { extra: {} } }} />

<script>
	let { name = 'n', ...rest } = $props();
</script>

<p>{name} {rest.extra}</p>
