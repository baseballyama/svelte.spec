<script>
	let pair = [1, 2, 3];
	$: [first, , third = 'none', ...rest] = pair;
</script>

<button on:click={() => (pair = [10])}>set</button>
<p>{first} {third} {rest.length}</p>
