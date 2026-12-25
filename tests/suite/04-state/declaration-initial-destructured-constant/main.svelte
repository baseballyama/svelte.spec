<script>
	const { ...letters } = 'ab';
	let copy = $state(letters);
</script>

<button onclick={() => (copy[0] = 'x')}>{copy[0]}{copy[1]}</button>
