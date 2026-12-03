<script>
	let trigger = $state(0);
	let a = $state(0);
	$effect(() => {
		console.log('parent ' + trigger + ' ' + a);
		if (trigger === 1 && a === 0) {
			$effect.pre(() => {
				a = 1;
			});
		}
	});
</script>

<button onclick={() => trigger++}>trigger</button>
<p>{a}</p>
