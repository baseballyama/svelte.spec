<svelte:options runes />
<script>
	let { fns, g, ...rest } = $props();
</script>

<span {...rest}></span><u use:fns.d></u>
