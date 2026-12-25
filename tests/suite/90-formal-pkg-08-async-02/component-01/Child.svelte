<script>
	let { q, s0, s1, s2, d0, d1 } = $props();

	let a0 = $derived(await q(0, s0));
</script>

<div><i class="c">{$effect.pending()}</i><b>{a0}</b><b>{s0}</b><b>{await q(2, (a0 + a0))}</b><b>{await q(3, d1)}</b></div>
