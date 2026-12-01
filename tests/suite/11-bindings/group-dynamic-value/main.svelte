<script>
	let selected = $state('x');
	let v = $state('y');
</script>

<input type="radio" bind:group={selected} value={v} />
<button onclick={() => (v = 'x')}>x</button>
