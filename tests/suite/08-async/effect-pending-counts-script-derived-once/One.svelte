<script>
	let { q } = $props();
	let a = $derived(await q());
</script>

<b>{a}</b>
