<script>
	let count = $state(0);
	let name = $state('a');

	console.log('before');
	$inspect(count, name).with((type, ...values) => {
		console.log(type, ...values);
	});
	console.log('after');
</script>

<button
	onclick={() => {
		count++;
		console.log('between');
		name = 'b';
	}}>update</button
>
