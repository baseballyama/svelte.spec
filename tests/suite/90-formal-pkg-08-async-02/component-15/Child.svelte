<script>
	let { q, s0, s1, d0 } = $props();

	let a0 = $derived(await q(0, s0));
</script>

<div><i class="c">{$effect.pending()}</i><b>{a0}</b></div>
