<svelte:options runes />

<script>
	let { a: v0, b: v1 } = $props();
	let v2 = $state(v1);
</script>

<meta name={v0} />
