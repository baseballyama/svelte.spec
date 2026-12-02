<script>
	let value = $state('abc');
</script>

<input
	bind:value={() => value,
	(v) => {
		if (v.length <= 3) value = v;
	}}
/>
<output>{value}</output>
