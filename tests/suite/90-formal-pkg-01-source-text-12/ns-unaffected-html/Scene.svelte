<script>
	let { v, t } = $props();
</script><div><svelte:element this={t}>{v}</svelte:element><a>x</a></div><svg viewBox="0 0 1 1"><foreignObject><svelte:element this={t} /><p></p></foreignObject><a><svelte:element this={t} /></a></svg><math><mi>{v}</mi></math>{#if v}<p>{v}</p>{:else}<circle r={v} />{/if}