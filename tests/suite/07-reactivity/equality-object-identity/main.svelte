<script>
	let obj = $state.raw({ value: 1 });
	$effect(() => {
		console.log('value ' + obj.value);
	});
</script>

<button onclick={() => { obj.value = 2; obj = obj; }}>same object</button>
<button onclick={() => { obj = { value: obj.value }; }}>new object</button>
