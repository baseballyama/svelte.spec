<script>
	let show = $state(true);
</script>

<button onclick={() => (show = false)}>go</button>
{#if show}<div><span>x</span></div>{/if}
