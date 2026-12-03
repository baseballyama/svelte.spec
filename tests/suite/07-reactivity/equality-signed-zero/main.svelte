<script>
	let z = $state(0);
	$effect(() => {
		console.log(Object.is(z, -0) ? 'minus zero' : 'plus zero');
	});
</script>

<button onclick={() => { z = -0; console.log(Object.is(z, -0) ? 'read minus zero' : 'read plus zero'); }}>minus</button>
