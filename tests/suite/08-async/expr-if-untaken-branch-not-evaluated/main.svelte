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

{#if await load('if 1')}
	{await load('yes')}
{:else if await fail('else-if 1')}
	{await fail('else-if branch 1')}
{:else}
	{await fail('else 1')}
{/if}
{#if await load('')}
	{await fail('if branch 2')}
{:else if await load('else-if 2')}
	{await load('also')}
{:else}
	{await fail('else 2')}
{/if}
