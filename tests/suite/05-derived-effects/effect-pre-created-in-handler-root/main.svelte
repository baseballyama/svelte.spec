<script>
	let n = $state(0);
	let stop;
</script>

<button
	onclick={() => {
		stop = $effect.root(() => {
			console.log('root start');
			$effect.pre(() => {
				console.log('pre ' + n);
			});
			console.log('root end');
		});
		console.log('after');
	}}>create</button
>
<button onclick={() => n++}>inc</button>
<button onclick={() => stop()}>stop</button>
