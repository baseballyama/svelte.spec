<script>
	let list = $state.raw([]);

	function add() {
		const item = $state({ name: 'a' + list.length });
		list = [...list, item];
	}
</script>

<button onclick={add}>add</button>
<button onclick={() => (list[0].name = 'renamed')}>rename</button>

{#each list as item}
	<p>{item.name}</p>
{/each}
