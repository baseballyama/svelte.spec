<script>
	import { crossfade } from 'svelte/transition';
	const [send, receive] = crossfade({ duration: 120, easing: (t) => t });
	let todo = $state([1, 2]);
	let done = $state([]);
	function finish(id) {
		todo = todo.filter((t) => t !== id);
		done.push(id);
	}
</script>

<button onclick={() => finish(1)}>finish</button>
<ul class="todo">
	{#each todo as id (id)}
		<li data-id={id} in:receive={{ key: id }} out:send={{ key: id }}>{id}</li>
	{/each}
</ul>
<ul class="done">
	{#each done as id (id)}
		<li data-id={id} in:receive={{ key: id }} out:send={{ key: id }}>{id}</li>
	{/each}
</ul>
