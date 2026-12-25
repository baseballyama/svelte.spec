<script>
	let act = (node) => console.log(node.nodeName);
	const swap = () => {
		act = null;
	};
	const p = Promise.resolve((node) => console.log(node.nodeName));
</script>

<button onclick={swap}>swap</button>
{#await p then act}<p use:act></p>{/await}
