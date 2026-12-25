<script>
	export let act;
	const list = [(node) => console.log(node.nodeName)];
</script>

{#each list as act}<p use:act></p>{/each}
