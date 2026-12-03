<script>
	let visible = true;
	let count = 0;
</script>

<button class="toggle" on:click={() => (visible = !visible)}>toggle</button>
{#if visible}
	<input on:blur={() => (count += 1)} />
{/if}
<p>{count}</p>
