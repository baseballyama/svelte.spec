<script>
	let x;
</script>

{x}
{#each [1] as { a = (() => { $: x = 1; })() } (a)}{a}{/each}
