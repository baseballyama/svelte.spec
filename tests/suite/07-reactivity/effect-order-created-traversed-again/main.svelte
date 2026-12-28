<script>
	import Item from './Item.svelte';

	let items = $state.raw(['a']);
	let version = $state(0);

	function set(value) {
		items = value;
		version += 1;
	}
</script>

<button onclick={() => set(['a', 'b'])}>keep</button>
<button onclick={() => set(['c', 'd', 'e'])}>change</button>

{#each items as item, i}<p>{item}</p><Item {i} {version} />{/each}
