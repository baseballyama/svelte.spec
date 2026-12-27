<svelte:options runes={true} customRenderer="./a.js" />
<script>
	let { k = $bindable('d'), ...rest } = $props();
</script>
<i {...rest}></i>
