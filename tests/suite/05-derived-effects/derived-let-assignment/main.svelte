<script>
	let n = $state(0);
	let d = $derived(n);
	function f() {
		d = 1;
		d++;
	}
	console.log(f);
</script>
