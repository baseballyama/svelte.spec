<script>
	export let act;
	const p = Promise.resolve((node) => console.log(node.nodeName));
</script>

{#await p then act}<p use:act></p>{/await}
