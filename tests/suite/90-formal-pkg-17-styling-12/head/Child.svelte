<script>
	let { deep } = $props();
</script>

<b>b</b><svelte:head>{#if deep}<style>p { color: rgb(2, 2, 2); }</style>{/if}</svelte:head><i><style>i { color: rgb(4, 4, 4); }</style></i>
