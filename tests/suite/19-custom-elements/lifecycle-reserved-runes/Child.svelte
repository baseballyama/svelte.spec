<svelte:options customElement="ce-t-reserved-runes" />

<script>
	let props = $props();
</script>

<p>{JSON.stringify(Object.keys(props))} {'$$host' in props} {'$$slots' in props}</p>
<slot />
