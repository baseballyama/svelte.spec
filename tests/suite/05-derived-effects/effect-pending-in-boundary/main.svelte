<script>
	let n = $state(0);
</script>

<svelte:boundary>
	<p>{$effect.pending()} {n}</p>
</svelte:boundary>
<button onclick={() => n++}>inc</button>
