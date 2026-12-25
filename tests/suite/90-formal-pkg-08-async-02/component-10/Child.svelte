<script>
	let { q, s0, s1, s2 } = $props();

	let a0 = $derived(await q(0, s2));
	let a1 = $derived(await q(1, (a0 + s2)));
</script>

<div><i class="c">{$effect.pending()}</i><b>{a0}</b><b>{a1}</b><b>{await q(2, (s0 + s0))}</b><b>{await q(4, (s2 + s1))}</b></div>
