<script>
	const collection = {
		length: 1,
		0: 'idx',
		*[Symbol.iterator]() {
			yield 'iter';
			yield 'iter2';
		}
	};
</script>

<p>{#each collection as x}<i>{x}</i>{/each}</p>
