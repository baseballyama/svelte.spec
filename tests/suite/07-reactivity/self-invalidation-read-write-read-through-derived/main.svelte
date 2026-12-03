<script>
	let s = $state(0);
	const d = $derived(s * 2);
	let once = true;
	$effect(() => {
		const first = d;
		if (once) {
			once = false;
			s = 1;
		}
		const second = d;
		console.log(first + ' ' + second);
	});
</script>
