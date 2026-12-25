<script>
	let s = $state(0);
	let t = $state(0);
	let overwrite = false;

	$effect(() => {
		s;
		return () => {
			t = 5;
		};
	});

	$effect(() => {
		if (s > 0 && overwrite) t = 6;
	});

	$effect(() => {
		s;
		return () => console.log(`${s} ${t}`);
	});
</script>

<button
	onclick={() => {
		s++;
		overwrite = false;
	}}>s</button
>
<button
	onclick={() => {
		s++;
		overwrite = true;
	}}>s and overwrite</button
>
