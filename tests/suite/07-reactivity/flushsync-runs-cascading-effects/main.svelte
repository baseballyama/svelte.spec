<script>
	let a = $state(0);
	let b = $state(0);
	let c = $state(0);
	$effect(() => {
		b = a * 2;
	});
	$effect(() => {
		c = b + 1;
	});
</script>

<button onclick={() => a++}>go</button>
<p>{a} {b} {c}</p>
