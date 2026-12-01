<script>
	let value = $state('');
	let checked = $state(false);
</script>

<input oninput={() => console.log('input ' + value)} bind:value />
<input type="checkbox" bind:checked onchange={() => console.log('change ' + checked)} />
