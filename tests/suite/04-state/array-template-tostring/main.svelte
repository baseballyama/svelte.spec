<script>
	let array = $state([1, 2, 3]);
</script>

<button onclick={() => array.push(array.length + 1)}>add</button>
<span>{array}</span>
