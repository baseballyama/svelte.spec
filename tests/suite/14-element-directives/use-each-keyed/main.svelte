<script>
	let items = $state(['a', 'b']);
	function act(node, value) {
		console.log('called', value);
		return {
			update: (v) => console.log('update', v),
			destroy: () => console.log('destroy', value)
		};
	}
</script>

<button onclick={() => (items = ['b', 'a'])}>reverse</button>
<button onclick={() => (items = ['b', 'a', 'c'])}>add</button>
<button onclick={() => (items = ['c'])}>remove</button>
{#each items as item (item)}
	<p use:act={item}>{item}</p>
{/each}
