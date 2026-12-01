<script>
	let count = $state(0);
	let doubled = $state(0);
	let pre = $state(0);
	$effect.pre(() => {
		pre = count + 1;
	});
	$effect(() => {
		doubled = count * 2;
	});
</script>

<button onclick={() => count++}>inc</button>
<p>{pre} {doubled}</p>
