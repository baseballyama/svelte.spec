<svelte:options immutable />

<script>
	let todos = [{ done: false }, { done: false }];
	function toggle(i) {
		todos[i].done = true;
	}
	function replace(i) {
		todos = todos.map((t, j) => (j === i ? { done: true } : t));
	}
</script>

{#each todos as todo, i}
	<p>{todo.done}</p>
	<button on:click={() => toggle(i)}>mutate</button>
	<button on:click={() => replace(i)}>replace</button>
{/each}
