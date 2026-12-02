<script>
	import { fromAction } from 'svelte/attachments';
	let items = $state([{ id: 1, n: 0 }, { id: 2, n: 0 }]);

	function action(node, value) {
		const id = node.dataset.id;
		console.log('create ' + id + ' ' + value);
		return {
			update: (v) => console.log('update ' + id + ' ' + v),
			destroy: () => console.log('destroy ' + id)
		};
	}
</script>

<button onclick={() => items[1].n++}>bump</button>
<button onclick={() => items.shift()}>shift</button>
<button onclick={() => items.push({ id: 3, n: 0 })}>push</button>
{#each items as item (item.id)}
	<p data-id={item.id} {@attach fromAction(action, () => item.n)}>{item.id}</p>
{/each}
