<svelte:options runes />
<script>
	let { obj = $bindable() } = $props();
</script>

<button onclick={() => obj.n++}>c</button>
