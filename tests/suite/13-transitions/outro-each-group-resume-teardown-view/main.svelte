<script>
	import Child from './Child.svelte';

	let items = $state([1, 2, 3]);
	let value = $state('before');

	function t(node, duration) {
		return { duration };
	}

	function remove() {
		items = [1];
		value = 'removal';
	}

	function restore() {
		items = [1, 3];
		value = 'restored';
	}
</script>

<button onclick={remove}>remove</button>
<button onclick={restore}>restore 3</button>

{#each items as item (item)}
	<p out:t={item === 2 ? 0 : 100}><Child read={() => [item, value]} /></p>
{/each}
