<script>
	let numbers = [1, 2];
</script>

<button on:click={() => numbers.push(numbers.length + 1)}>push</button>
<button on:click={() => (numbers = numbers)}>assign</button>
<p>{numbers.join(',')}</p>
