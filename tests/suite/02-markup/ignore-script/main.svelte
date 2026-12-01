<script>
	let a = $state(0);
	let b = $state(0);
	// svelte-ignore state_referenced_locally
	console.log(a);
	console.log(b);
</script>

<button onclick={() => { a++; b++; }}>x</button>
