<svelte:options customElement="ce-t-propagate-prop" />

<script>
	export let count = 0;
</script>

<button onclick={() => count++}>{count}</button>
