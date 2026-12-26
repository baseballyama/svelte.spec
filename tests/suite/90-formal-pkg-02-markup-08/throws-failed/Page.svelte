<script>
	let { o, r } = $props();
</script>

<svelte:boundary><p>a {o.p.q}</p>{#snippet failed(e)}<b>{r.p.q}</b>{/snippet}</svelte:boundary>
