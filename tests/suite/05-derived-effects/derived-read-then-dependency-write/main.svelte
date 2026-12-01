<script>
	let n = $state(1);
	let d = $derived(n * 3);
	const first = d;
	n = 8;
</script>

<p>{first} {d}</p>
