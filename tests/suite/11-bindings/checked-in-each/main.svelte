<script>
	let todos = $state([
		{ t: 'a', done: false },
		{ t: 'b', done: true }
	]);
</script>

{#each todos as todo}
	<input type="checkbox" bind:checked={todo.done} />
{/each}
<button onclick={() => (todos = [...todos, { t: 'c', done: true }])}>add</button>
<output>{todos.filter((t) => t.done).map((t) => t.t).join(',')}</output>
