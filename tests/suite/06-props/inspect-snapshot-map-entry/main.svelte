<script>
	const entry = $state({ n: 0 });
	const map = new Map([['k', entry]]);

	$inspect(map, entry).with((type, m, e) => {
		console.log([type, m !== map, m.get('k') === entry, e === entry]);
	});
</script>
