<script>
	let { v } = $props();
</script>

<svelte:body onclick={v('f')} /><svelte:window onclick={v('f')} /><i>{v('a')}</i>
