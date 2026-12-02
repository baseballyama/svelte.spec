<script>
	let obj = $state({});
	let array = $state([]);

	$inspect(obj).with((type, v) => console.log('obj', type, JSON.stringify(v)));
	$inspect(array).with((type, v) => console.log('array', type, JSON.stringify(v)));
</script>

<button
	onclick={() => {
		obj.x = 'hello';
		array[0] = 'hello';
	}}>add</button
>
