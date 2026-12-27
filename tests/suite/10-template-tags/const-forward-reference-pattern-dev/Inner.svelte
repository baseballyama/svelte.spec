<script>
	let { b } = $props();
</script>

{#each [1] as x}
	{@const a = b}
	{@const [b] = [x]}
	<p>{a}{b}</p>
{/each}
