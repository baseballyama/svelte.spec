<script>
	let a = $state(1);
	let b = $state(1);
	let c = $state(1);
	$effect(() => {
		console.log('a', a);
	});
	$effect(() => {
		console.log('b', b);
	});
	$effect(() => {
		console.log('c', c);
	});
</script>

<button onclick={() => { c++; b++; a++; }}>inc</button>
