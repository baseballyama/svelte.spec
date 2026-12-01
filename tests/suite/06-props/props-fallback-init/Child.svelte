<script>
	let { value = make(), show = false } = $props();

	function make() {
		console.log('fallback evaluated');
		return 'fallback';
	}
</script>

{#if show}<p>{value}</p>{/if}
