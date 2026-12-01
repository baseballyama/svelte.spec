<script>
	const todos = $state([]);
</script>

<button onclick={() => todos.push({ done: false })}>add</button>
<button onclick={() => (todos[0].done = true)}>finish</button>
{#each todos as todo}<p>{todo.done}</p>{/each}
