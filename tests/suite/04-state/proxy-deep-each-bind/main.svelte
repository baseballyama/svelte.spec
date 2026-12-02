<script>
	let todos = $state([
		{ done: false, text: 'a' },
		{ done: true, text: 'b' }
	]);
</script>

{#each todos as todo}
	<input type="checkbox" bind:checked={todo.done} />
{/each}
<p>{todos.filter((t) => t.done).map((t) => t.text).join(',')}</p>
