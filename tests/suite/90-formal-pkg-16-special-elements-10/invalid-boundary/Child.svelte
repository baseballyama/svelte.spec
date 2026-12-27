<script>
	let { a, b } = $props();
</script>

[<svelte:boundary><p>x</p><svelte:element this={a}><svelte:element this={b}>y</svelte:element></svelte:element>{#snippet failed()}<i>failed</i>{/snippet}</svelte:boundary>]
