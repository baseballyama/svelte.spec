<script>
	let list = $state([1, 2]);

	/** @param {string} label */
	function make(label) {
		return () => {
			console.log(label);
			return { duration: 0 };
		};
	}

	const a = make('outer');
</script>

<button onclick={() => (list = [2, 1])}>reverse</button>
{#each [make('inner')] as a}
	<ul>
		{#each list as item (item)}
			<li animate:a>{item}</li>
		{/each}
	</ul>
{/each}
