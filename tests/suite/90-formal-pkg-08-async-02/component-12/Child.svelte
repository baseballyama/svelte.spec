<script>
	let { q, s0, s1, d0 } = $props();

	let a0 = $derived(await q(0, s0));
	let a1 = $derived(await q(1, a0));
</script>

<div><i class="c">{$effect.pending()}</i><b>{a0}</b><b>{a1}</b><b>{(s0 + s0)}</b><b>{await q(2, a0)}</b><b>{await q(3, (s0 + d0))}</b></div>
