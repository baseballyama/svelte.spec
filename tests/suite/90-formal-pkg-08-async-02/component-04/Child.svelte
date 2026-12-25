<script>
	let { q, s0, s1 } = $props();

	let a0 = $derived(await q(0, (s1 + s0)));
	let a1 = $derived(await q(1, s1));
</script>

<div><i class="c">{$effect.pending()}</i><b>{a0}</b><b>{a1}</b><svelte:boundary><div><i class="c">{$effect.pending()}</i><b>{await q(2, s0)}</b><b>{await q(3, (s1 + s0))}</b></div>{#snippet pending()}<i>p2</i>{/snippet}</svelte:boundary></div>
