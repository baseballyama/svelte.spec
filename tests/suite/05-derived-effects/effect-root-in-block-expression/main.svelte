<script>
	let n = $state(0);
	let count = $state(0);
	let stop;

	function observe(n) {
		stop ??= $effect.root(() => {
			$effect(() => {
				console.log(count);
			});
		});
		return n;
	}
</script>

<button onclick={() => n++}>rerun</button>
<button onclick={() => count++}>count</button>
{#key observe(n)}<p>{n}</p>{/key}
