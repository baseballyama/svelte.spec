<script>
	let text = $state();
	const label = (key) => `seed ${key}`;
</script>

<div contenteditable="true" bind:textContent={text}><em>{label('x')}</em></div>
