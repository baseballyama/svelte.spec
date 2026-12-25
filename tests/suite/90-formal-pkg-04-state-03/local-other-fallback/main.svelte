<script>
	let v = $state(0);
	const o = {};
	let { a = v } = o;
	let [b = v] = [];
	let { c = v } = $state({});
	let { d = v } = $derived(o);
	console.log(() => [a, b, c, d]);
</script>
