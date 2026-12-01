<script>
	const plain = { top: null, inner: null };
</script>

<div bind:this={plain.top}></div>
{#if true}
	<span bind:this={plain.inner}></span>
{/if}
