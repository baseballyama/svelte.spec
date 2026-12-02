<script>
	const items = [
		{ id: 1, name: 'a' },
		{ id: 2, name: 'b' }
	];
	let currentId = $state(1);
	let current = $derived(items.find((item) => item.id === currentId));
	let visible = $state(true);
</script>

{#if visible}
	<p>{current.name}</p>
{/if}
<button onclick={() => (currentId = currentId === 1 ? 2 : 1)}>switch</button>
<button onclick={() => (visible = !visible)}>toggle</button>
