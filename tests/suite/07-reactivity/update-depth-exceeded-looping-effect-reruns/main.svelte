<script>
	let on = $state(false);
	let n = $state(0);

	$effect(() => {
		if (on) n = n + 1;
		else console.log('off');
	});
</script>

<button onclick={() => (on = !on)}>on</button>
