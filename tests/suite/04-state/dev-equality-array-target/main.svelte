<script>
	const arr = [1];
	const pa = $state(arr);
	const obj = {};
	const po = $state(obj);
</script>

<button onclick={() => console.log(pa === arr, [pa].includes(arr))}>compare</button>
