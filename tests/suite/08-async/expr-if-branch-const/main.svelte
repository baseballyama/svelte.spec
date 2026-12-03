<script>
	function load(value) {
		console.log(value);
		return Promise.resolve(value);
	}
</script>

{#if false}
	{@const one = await load(1)}
	{one}
{:else if false}
	{@const two = await load(2)}
	{two}
{:else}
	{@const three = await load(3)}
	{three}
{/if}
