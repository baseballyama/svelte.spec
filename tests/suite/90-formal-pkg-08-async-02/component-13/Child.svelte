<script>
	let { q, s0, s1, s2, d0 } = $props();

	let a0 = $derived(await q(0, d0));
	let a1 = $derived(await q(1, a0));
</script>

<div><i class="c">{$effect.pending()}</i><b>{a0}</b><b>{a1}</b><b>{s0}</b><b>{await q(2, s0)}</b><b>{await q(3, a0)}</b><svelte:boundary><div><i class="c">{$effect.pending()}</i></div>{#snippet pending()}<i>p2</i>{/snippet}</svelte:boundary></div>
