<script>
	let n = $state(1);
	let get;
	const stop = $effect.root(() => {
		const d = $derived.by(() => {
			console.log('eval');
			return n * 2;
		});
		get = () => d;
	});
</script>

<button onclick={() => console.log(get())}>read</button>
<button onclick={() => stop()}>destroy</button>
