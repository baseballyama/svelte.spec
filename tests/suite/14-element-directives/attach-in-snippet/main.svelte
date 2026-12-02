<script>
	let items = $state(['a']);
	function att(label) {
		return (node) => {
			console.log('attach', label, node.parentNode.nodeName);
			return () => console.log('cleanup', label);
		};
	}
</script>

{#snippet row(label)}
	<span {@attach att(label)}>{label}</span>
{/snippet}

<button onclick={() => items.push('b')}>add</button>
<button onclick={() => items.shift()}>shift</button>
<div>
	{#each items as item (item)}
		{@render row(item)}
	{/each}
</div>
