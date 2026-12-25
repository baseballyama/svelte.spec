<script>
	let act = (node) => console.log(node.nodeName);
	const swap = () => {
		act = null;
	};
	const other = (node) => console.log(node.nodeName);
</script>

<button onclick={swap}>swap</button>
{#if swap}
	<p use:act></p>
	{@const act = other}
{/if}
