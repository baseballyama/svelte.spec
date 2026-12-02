<svelte:options customElement="ce-t-template-if-item" />

<script>
	let clicks = $state(0);
</script>

<button onclick={() => clicks++}>{clicks}</button>
