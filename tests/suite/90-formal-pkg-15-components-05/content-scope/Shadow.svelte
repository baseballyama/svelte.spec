<script>
	let { children, x = 'x of the child', a = 'a of the child' } = $props();
</script>{#each [7] as i}<div>{x}, {a}, {i}: {@render children()}</div>{/each}