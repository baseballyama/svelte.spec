<script>
	export let todos;
</script>

{#each todos as todo}
	<p>{$todo.done}</p>
{/each}
