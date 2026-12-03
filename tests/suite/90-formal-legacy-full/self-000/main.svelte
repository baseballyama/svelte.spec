<script>
	export let n;
</script>

<svelte:self n={n - 2} />a{n}<svelte:self n={n - 1} />
