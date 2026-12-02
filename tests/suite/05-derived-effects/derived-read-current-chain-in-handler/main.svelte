<script>
	let n = $state(1);
	let a = $derived(n * 2);
	let b = $derived(a + 1);
</script>

<button
	onclick={() => {
		console.log(b);
		n = 5;
		console.log(b);
		n = 6;
		console.log(a, b);
	}}>go</button
>
<p>{b}</p>
