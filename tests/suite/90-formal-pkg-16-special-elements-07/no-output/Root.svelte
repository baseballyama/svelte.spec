<script>
	import Inner from './Inner.svelte';
	let { v } = $props();
</script>

<svelte:window onresize={v('f')} /><p>{v('a')}</p><svelte:document onclick={v('f')} /><Inner {v} /><svelte:body onclick={v('f')} />end
