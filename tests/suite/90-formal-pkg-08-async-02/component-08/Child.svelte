<script>
	let { q, s0, s1, s2, d0 } = $props();

	let a0 = $derived(await q(0, s2));
</script>

<div><i class="c">{$effect.pending()}</i><b>{a0}</b><b>{await q(1, (s0 + s0))}</b><b>{await q(2, d0)}</b></div>
