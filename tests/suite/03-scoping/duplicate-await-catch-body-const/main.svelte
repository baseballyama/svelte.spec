<script>
	let p = $state(Promise.resolve(1));
</script>

{#await p}
	w
{:catch e}
	{@const e = 1}
	{e}
{/await}
