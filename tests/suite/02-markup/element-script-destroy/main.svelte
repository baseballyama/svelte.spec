<script>
	let show = $state(true);
</script>

<button onclick={() => (show = !show)}>toggle</button>
<div>
	{#if show}<p>a</p><script>void 0</script>{/if}
	{#if show}<script>void 1</script>{/if}
	{#if show}<script>void 2</script><p>b</p>{/if}
</div>
