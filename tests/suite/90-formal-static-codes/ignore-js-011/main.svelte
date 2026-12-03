<script>
	let a = $state(1);
	// svelte-ignore non_reactive_update
	let count = 0;
</script>

<button onclick={() => count++}>{count}{a}</button>
