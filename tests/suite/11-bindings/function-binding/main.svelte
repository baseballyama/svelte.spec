<script>
	let value = $state('Abc');
</script>

<input
	bind:value={
		() => {
			console.log('get');
			return value;
		},
		(v) => {
			console.log('set ' + v);
			value = v.toUpperCase();
		}
	}
/>
<output>{value}</output>
