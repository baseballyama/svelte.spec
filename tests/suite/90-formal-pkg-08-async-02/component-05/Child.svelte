<script>
	let { q, s0, s1, s2, d0 } = $props();

	let a0 = $derived(await q(0, (s2 + d0)));
</script>

<div><i class="c">{$effect.pending()}</i><b>{a0}</b><b>{(d0 ? d0 : s1)}</b><b>{await q(1, (s2 + s0))}</b><b>{await q(2, a0)}</b><svelte:boundary><div><i class="c">{$effect.pending()}</i><b>{(d0 + a0)}</b></div>{#snippet pending()}<i>p2</i>{/snippet}</svelte:boundary></div>
