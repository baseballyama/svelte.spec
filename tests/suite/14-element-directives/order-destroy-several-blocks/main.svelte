<script>
	let items = $state([1, 2]);
	let inner = $state(true);

	function log(node, name) {
		return { destroy: () => console.log(name) };
	}
</script>

<button onclick={() => { items = [1]; inner = false; }}>change</button>

{#each items as item (item)}
	<div use:log={`div ${item}`}>
		{#if inner}<i use:log={`i ${item}`}></i>{/if}
	</div>
{/each}
