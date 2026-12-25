<script>
	let { q, s0, s1, s2, d0 } = $props();

	let a0 = $derived(await q(0, d0));
</script>

<div><i class="c">{$effect.pending()}</i><b>{a0}</b><b>{s1}</b></div>
