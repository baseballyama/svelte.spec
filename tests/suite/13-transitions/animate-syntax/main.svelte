<script>
	function f() {
		return {};
	}
	let items = $state([1, 2]);
</script>

<ul>
	{#each items as item (item)}
		<li animate:f>{item}</li>
	{/each}
	{#each items as item (item)}
		<li animate:f|foo={{ duration: 1 }}>{item}</li>
	{/each}
	{#each items as item (item)}
		<li animate:f = "{{}}">{item}</li>
	{/each}
	{#each items as item (item)}
		<svelte:element this={'li'} animate:f>{item}</svelte:element>
	{/each}
</ul>
