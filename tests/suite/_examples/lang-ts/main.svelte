<script lang="ts">
	import { createTodos, type Todo } from './todos.svelte.ts';

	interface Props {
		initial: string[];
	}

	let { initial }: Props = $props();
	const todos = createTodos(initial);

	function label(todo: Todo): string {
		return todo.done ? `${todo.text} (done)` : todo.text;
	}
</script>

{#each todos.items as todo (todo.text)}
	<button onclick={() => todos.toggle(todo.text)}>{label(todo)}</button>
{/each}
<p>{todos.remaining as number} left</p>
