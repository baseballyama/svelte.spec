<script>
	let count;
	let trigger = $state(0);
	$effect(() => {
		trigger;
		if (!count || count.value < 2) {
			count ??= (() => {
				let v = $state(0);
				return { get value() { return v; }, set value(x) { v = x; } };
			})();
			console.log('run ' + count.value);
			count.value += 1;
		}
	});
</script>

<button onclick={() => trigger++}>trigger</button>
