<script>
	let n = $state(1);
</script>

<div>
	{#snippet empty()}{/snippet}
	{#snippet show(v)}<b>{v}</b>{/snippet}
	{@render show(n)}
	<span>something</span>
	<button onclick={() => n++}>inc</button>
</div>
