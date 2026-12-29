<script>
	let n = $state(1);
	let nan = $derived(n * NaN);
	let one = $derived(n);
	let none = $derived(n === 1 ? null : n);
	function right(value) {
		console.log('right');
		return value;
	}
	$effect(() => {
		console.log(`nan ${nan}`);
	});
	$effect(() => {
		console.log(`one ${one}`);
	});
	$effect(() => {
		console.log(`none ${none}`);
	});
</script>

<button onclick={() => console.log(`value ${(nan ??= right(2))}`)}>NaN</button>
<button onclick={() => console.log(`value ${(one ||= right(2))}`)}>equal</button>
<button onclick={() => console.log(`value ${(none ??= right(2))}`)}>assigned</button>
