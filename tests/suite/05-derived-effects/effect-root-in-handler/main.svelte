<script>
	let n = $state(0);
	let stop;
	function start() {
		stop = $effect.root(() => {
			$effect(() => {
				console.log('effect ' + n);
			});
		});
	}
</script>

<button onclick={start}>start</button>
<button onclick={() => n++}>inc</button>
<button onclick={() => stop()}>stop</button>
