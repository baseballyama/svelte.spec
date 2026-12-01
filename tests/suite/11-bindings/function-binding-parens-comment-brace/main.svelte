<script>
	let v = $state('');
</script>

<input bind:value={(/* { */ () => v, (x) => (v = x))} />
