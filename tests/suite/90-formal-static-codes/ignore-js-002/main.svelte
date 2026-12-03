<script>
	let { x } = $props();
</script>

<button onclick={() => {
	// svelte-ignore foo
	console.log(x);
}}>b</button>
