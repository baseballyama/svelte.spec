<script>
	function load(value) {
		console.log(value);
		return Promise.resolve(value);
	}

	function fail(value) {
		console.log(value);
		return Promise.reject(new Error(value));
	}
</script>

{#each await load([]) as item}
	{await fail('body of empty each')}
{:else}
	{await load('else of empty each')}
{/each}
{#each ['a', 'b'] as item}
	<span>{await load(`item ${item}`)}</span>
{:else}
	{await fail('else of non-empty each')}
{/each}
