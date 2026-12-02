<script>
	import { flip } from 'svelte/animate';

	let todos = [
		{ id: 1, done: false, description: 'write some docs' },
		{ id: 2, done: false, description: 'start writing JSConf talk' },
		{ id: 3, done: false, description: 'buy some milk' }
	];

	function update() {
		todos = Array.from(todos).reverse();
	}
</script>

<button on:click={update}>Shuffle</button>

<div class="list">
	{#each todos as todo (todo.id)}
		<label animate:flip>
			<input type="checkbox" bind:checked={todo.done} />
			{todo.description}
		</label>
	{/each}
</div>
