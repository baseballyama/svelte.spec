<script>
	let count = $state(0);
	let obj = { get: (n) => 'first ' + n };
	let fmt = (n) => 'first ' + n;
	let a = $derived(obj.get(count));
	let b = $derived(fmt(count));
	let c = $derived(later + count);
	obj = { get: (n) => 'second ' + n };
	fmt = (n) => 'second ' + n;
	const later = 'late ';
</script>

<button onclick={() => count++}>{a} | {b} | {c}</button>
