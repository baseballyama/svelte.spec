<script>
	let n = $state(1);
	let get;
	const stop = $effect.root(() => {
		const d = $derived.by(() => {
			console.log('eval ' + n);
			return n * 2;
		});
		get = () => d;
	});
	function destroy() {
		stop();
	}
	function read() {
		console.log(get());
	}
</script>

<button onclick={destroy}>destroy</button>
<button onclick={read}>read</button>
<button onclick={() => (n = 5)}>write</button>
