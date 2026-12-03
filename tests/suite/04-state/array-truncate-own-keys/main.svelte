<script>
	let a = $state([10, 20, 30]);
	let keys = $state('');
	$effect(() => {
		keys = Reflect.ownKeys(a).join(',');
	});
</script>

<button onclick={() => (a.length = 1)}>truncate</button>
<output>{keys}</output>
