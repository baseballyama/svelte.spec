<script>
	let { q, s0, s1, d0 } = $props();

	let a0 = $derived(await q(0, d0));
	let a1 = $derived(await q(1, (a0 + s1)));
</script>

<div><i class="c">{$effect.pending()}</i><b>{a0}</b><b>{a1}</b><b>{await q(3, (s1 + a0))}</b><b>{await q(5, d0)}</b><svelte:boundary><div><i class="c">{$effect.pending()}</i><b>{s0}</b></div></svelte:boundary></div>
