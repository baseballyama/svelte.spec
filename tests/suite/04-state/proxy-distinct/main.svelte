<script>
	let object = { count: 0 };

	let a = $state(object);
	let b = $state(object);
</script>

<button onclick={() => (a.count += 1)}>{a.count}</button>
<button onclick={() => (b.count += 1)}>{b.count}</button>
