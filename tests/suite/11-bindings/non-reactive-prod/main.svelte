<script>
	const plain = { text: 'a' };
	let show = $state(true);
</script>

<input bind:value={plain.text} />
{#if show}
	<div bind:this={plain.el}></div>
{/if}
