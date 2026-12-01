<script>
	let n = $state(0);
	let stop;
	console.log('before');
	stop = $effect.root(() => {
		console.log('root');
		$effect(() => {
			console.log('inner ' + n);
			return () => console.log('inner teardown');
		});
		return () => console.log('root teardown');
	});
	console.log('after');
</script>

<button onclick={() => n++}>inc</button>
<button onclick={() => stop()}>stop</button>
