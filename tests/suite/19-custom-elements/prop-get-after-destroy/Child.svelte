<svelte:options customElement="ce-t-prop-get-destroy" />

<script>
	let { count = 0 } = $props();
</script>

<button onclick={() => (count = 7)}>{count}</button>
