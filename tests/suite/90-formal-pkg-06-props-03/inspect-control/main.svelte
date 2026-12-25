<script>
	let { a } = $props();
	let s = $state(0);
	s = 1;
	$inspect(a, s);
	console.log(a, s);
</script>
