<script>
	const object = $state({ y: 1, z: 1 });

	$effect(() => {
		object.y;
		return () => {
			console.log(Object.keys(object).join() + ' ' + ('z' in object) + ' ' + ('x' in object));
		};
	});
</script>

<button
	onclick={() => {
		object.x = 1;
		delete object.y;
		delete object.z;
	}}>change</button
>
