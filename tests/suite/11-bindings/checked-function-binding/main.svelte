<script>
	let check = $state(true);
</script>

<input
	type="checkbox"
	bind:checked={() => check,
	(v) => {
		console.log('set', v);
		check = v;
	}}
/>
<button onclick={() => (check = 1)}>on</button>
<output>{check}</output>
