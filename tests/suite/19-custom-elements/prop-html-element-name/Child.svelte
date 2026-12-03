<svelte:options customElement="ce-t-prop-title" />

<script>
	let { title = 'none' } = $props();
</script>

<p>{title}</p>
