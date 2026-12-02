<script>
	let x = $state(1);
	let y = $state(1);
	let z = $derived(x * y);
</script>

<button
	onclick={() => {
		x = 0;
		console.log(z);
		y = 0;
		console.log(z);
	}}>{z}</button
>
