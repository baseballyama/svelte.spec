<script>
	const zero = $state([0]);
	const other = $state([1]);

	$effect(() => {
		zero[0];
		console.log('effect');
	});

	function go() {
		zero.fill(-0);
		other.fill(5);
		console.log(`zero ${Object.is(zero[0], 0)}`);
		console.log(`other ${other[0]}`);
	}
</script>

<button onclick={go}>go</button>
