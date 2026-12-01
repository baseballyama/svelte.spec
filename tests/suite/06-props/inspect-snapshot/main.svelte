<script>
	let object = $state({ list: [1] });

	$inspect(object).with((type, value) => {
		console.log(value === object, value.list === object.list, Array.isArray(value.list));
		value.list.push('ignored');
	});
</script>

<p>{object.list.join(',')}</p>
