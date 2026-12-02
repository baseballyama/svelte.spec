<script>
	import { flip } from 'svelte/animate';

	let todos = [
		{ id: 1, description: 'write some docs' },
		{ id: 2, description: 'start writing JSConf talk' },
		{ id: 3, description: 'buy some milk' }
	];

	function update() {
		todos = [...todos];
		todos.pop();
	}
</script>

<button on:click={update}>Remove last</button>

<div class="list">
	{#each todos as todo (todo.id)}
		<label animate:flip>{todo.description}</label>
	{/each}
</div>
