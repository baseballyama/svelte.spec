<script>
	let list = $state([1]);
</script>

{@debug list}
<button onclick={() => list.push(2)}>push</button>
