<script>
	let p = $state(Promise.resolve(1));
</script>

{#await p then a}
	{#if a}
		{@const a = 2}
		{a}
	{/if}
{/await}
