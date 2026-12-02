<script>
	let p = $state(Promise.resolve(1));
</script>

{#await p}
	w
{:catch { a, b: [a] }}
	{a}
{/await}
