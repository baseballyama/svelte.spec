<script>
	let state = $state(1);
	let derived = $derived(state * 2);
	let x = $state(2);
	let y = $derived(x + derived);
</script>

<p>{y}</p>
