<svelte:options runes={false} />

<script>
	let settings = { size: 1 };
	let n = 1;
	function act(node, value) {
		const label = node.nodeName;
		return { update: (v) => console.log('update', label, JSON.stringify(v)) };
	}
</script>

<button on:click={() => (settings.size += 1)}>mutate</button>
<button on:click={() => (n = n)}>same</button>
<div use:act={settings}></div>
<p use:act={n}></p>
