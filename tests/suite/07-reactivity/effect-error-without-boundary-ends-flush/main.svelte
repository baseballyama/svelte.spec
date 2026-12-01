<script>
	let n = $state(0);
	let m = $state(0);
	$effect(() => {
		console.log('A ' + n);
		if (n === 1) throw new Error('boom');
	});
	$effect(() => {
		console.log('B ' + n + ' ' + m);
	});
</script>

<p>{n}</p>
<button onclick={() => n++}>n</button>
<button onclick={() => m++}>m</button>
