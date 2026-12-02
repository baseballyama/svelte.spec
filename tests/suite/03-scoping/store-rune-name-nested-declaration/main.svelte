<script module>
	class Box {
		static {
			let derived = 1;
			var state = 2;
		}
	}
</script>

<script>
	function f() {
		const effect = 0;
		return effect;
	}
	let count = $state(1);
	let double = $derived(count * 2);
	$effect(() => {
		console.log('effect', double, f());
	});
</script>

<p>{double}</p>
