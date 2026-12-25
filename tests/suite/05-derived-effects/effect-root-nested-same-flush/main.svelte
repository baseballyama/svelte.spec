<script>
	let a = $state(0);
	let b = $state(0);
	let created = false;

	$effect.pre(() => {
		a;
		if (created) return;
		created = true;

		$effect.root(() => {
			$effect.pre(() => {
				console.log(`b ${b}`);
			});
		});
	});
</script>

<button
	onclick={() => {
		a++;
		b++;
	}}>both</button
>
<button onclick={() => b++}>b</button>
