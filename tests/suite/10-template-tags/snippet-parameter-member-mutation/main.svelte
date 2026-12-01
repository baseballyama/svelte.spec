<script>
	let item = $state({ done: false });
</script>

{#snippet row(item)}
	<button onclick={() => (item.done = true)}>{item.done}</button>
{/snippet}

{@render row(item)}
