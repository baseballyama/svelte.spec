<svelte:options customElement="ce-t-prop-get" />

<script>
	let { name = 'fallback' } = $props();
</script>

<button onclick={() => (name = 'internal')}>{name}</button>
