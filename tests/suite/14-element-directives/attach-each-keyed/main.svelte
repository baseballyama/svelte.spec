<script>
	let items = $state(['a', 'b']);
	function att(label) {
		return (node) => {
			console.log('attach', label);
			return () => console.log('cleanup', label);
		};
	}
</script>

<button onclick={() => (items = ['b', 'a'])}>reverse</button>
<button onclick={() => (items = ['b'])}>remove</button>
{#each items as item (item)}
	<p {@attach att(item)}>{item}</p>
{/each}
