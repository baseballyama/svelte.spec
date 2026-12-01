<script>
	let n = $state(1);
	let get;
	const stop = $effect.root(() => {
		const d = $derived(n * 2);
		get = () => d;
	});
	function read() {
		console.log(get());
	}
	function destroy() {
		stop();
		n = 10;
	}
</script>

<button onclick={read}>read</button>
<button onclick={destroy}>destroy</button>
