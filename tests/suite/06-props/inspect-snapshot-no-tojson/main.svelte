<script>
	class T {
		x = 1;
		toJSON() {
			return 'json';
		}
	}

	const object = $state({ a: 1 });
	const instance = new T();
	const plain = { y: 1, toJSON: () => 'plain json' };

	$inspect(object, object, instance, plain).with((type, a, b, c, d) => {
		console.log(a === b, a === object, typeof c, c.x, Object.keys(d).join(','));
	});
</script>
