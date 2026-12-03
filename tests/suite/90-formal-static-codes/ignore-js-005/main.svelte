<script>
	let { x } = $props();
	function f(a) {}
	f(/* svelte-ignore foo */);
</script>

<p>{x}</p>
