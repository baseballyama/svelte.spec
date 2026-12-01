<script>
	let n = $state(0);
	$effect(() => {
		n;
		return function (...args) {
			console.log(this, args.length);
		};
	});
</script>

<button onclick={() => n++}>inc</button>
