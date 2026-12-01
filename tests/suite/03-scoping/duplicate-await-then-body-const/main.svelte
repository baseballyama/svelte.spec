<script>
	let p = $state(Promise.resolve(1));
</script>

{#await p then a}
	{@const a = 1}
	{a}
{/await}
