<script>
	export let items;
</script>

<ul>
	{#each items as item}
		<li><slot {item} index={items.indexOf(item)} /></li>
	{/each}
</ul>
