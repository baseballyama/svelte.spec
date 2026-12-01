<script>
	let n = 1;
</script>

<button on:click={() => n++}>inc</button>
{#if true}
	{@const a = b + 1}
	{@const b = n * 10}
	<p>{a} {b}</p>
{/if}
