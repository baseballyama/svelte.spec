<script>
	const a = 1;
	let b = $state(1);
</script>

<input
	bind:value={() => b, (a) => {
		a = 1;
		b = a;
	}}
/>
