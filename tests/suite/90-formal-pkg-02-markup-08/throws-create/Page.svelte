<script>
	let { on, o } = $props();
</script>

{#if on}<p>a <b>{o.p.q}</b></p>{:else}off{/if}
