<script>
	let props = $props();
</script>

{#each [{}] as { a = props.$$x }}<p>{a}</p>{/each}
