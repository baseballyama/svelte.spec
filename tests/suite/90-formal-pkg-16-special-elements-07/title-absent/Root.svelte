<script>
	let { v } = $props();
</script>

<svelte:head><meta name="m" content={v('a')} />{#if v('c')}<title>t</title>{/if}</svelte:head><p>{v('a')}</p>
