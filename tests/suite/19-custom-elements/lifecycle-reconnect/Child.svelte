<svelte:options customElement="ce-t-reconnect" />

<script>
	let { name = 'fallback' } = $props();
	let count = $state(0);
	console.log('init ' + name);
</script>

<button onclick={() => count++}>{name} {count}</button>
