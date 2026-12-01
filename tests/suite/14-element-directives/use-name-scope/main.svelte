<script>
	function act(node) {
		console.log('outer', node.nodeName);
	}
	const list = [(node) => console.log('each', node.nodeName)];
</script>

{#snippet s(act)}
	<span use:act></span>
{/snippet}

<div use:act></div>
{#each list as act}
	<p use:act></p>
{/each}
{#if true}
	{@const act = (node) => console.log('const', node.nodeName)}
	<i use:act></i>
{/if}
{@render s((node) => console.log('snippet', node.nodeName))}
