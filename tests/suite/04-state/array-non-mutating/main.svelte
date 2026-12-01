<script>
	const todos = $state([{ done: false }, { done: true }]);
	let remaining = $derived(todos.filter((t) => !t.done).length);
	let hasDone = $derived(todos.some((t) => t.done));
</script>

<button onclick={() => (todos[0].done = true)}>finish</button>
<button onclick={() => todos.push({ done: false })}>add</button>
<p>{remaining} {hasDone} {todos.map((t) => (t.done ? 'x' : 'o')).join('')}</p>
