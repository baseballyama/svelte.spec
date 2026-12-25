<script>
	let { q, s0, s1 } = $props();

	let a0 = $derived(await q(0, s1));
</script>

<div><i class="c">{$effect.pending()}</i><b>{a0}</b></div>
