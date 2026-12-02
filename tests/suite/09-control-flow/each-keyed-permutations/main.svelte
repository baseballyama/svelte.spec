<script>
	let items = $state(['a', 'b', 'c', 'd']);
	let n = 0;
	const permutations = [
		['d', 'c', 'b', 'a'],
		['b', 'a', 'd', 'c'],
		['c', 'a'],
		['e', 'c', 'f', 'a', 'g'],
		['a', 'b', 'c', 'd', 'e', 'f', 'g'],
		['g'],
		['b', 'g', 'a']
	];
</script>

<button onclick={() => (items = permutations[n++])}>next</button>
<p>{#each items as item (item)}<span>{item}</span>{/each}</p>
