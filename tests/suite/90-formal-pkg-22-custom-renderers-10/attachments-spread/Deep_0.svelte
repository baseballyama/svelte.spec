<svelte:options runes={true} />
<script>
	let { k = $bindable('d'), ...rest } = $props();
</script>
<i {...rest}></i>
