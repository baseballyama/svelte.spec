<script>
	let { value = $bindable() } = $props();
	if (value === undefined) value = 'set';
</script>

<svelte:head><meta name="spec-child" content={value} /></svelte:head>
<span>{value}</span>
