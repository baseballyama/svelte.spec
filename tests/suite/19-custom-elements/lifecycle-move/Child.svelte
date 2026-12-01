<svelte:options customElement="ce-t-move" />

<script>
	let count = $state(0);
	console.log('init');
	$effect(() => () => console.log('teardown'));
</script>

<button onclick={() => count++}>{count}</button>
