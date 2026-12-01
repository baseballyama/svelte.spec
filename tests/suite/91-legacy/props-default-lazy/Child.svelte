<script>
	function make() {
		console.log('default evaluated');
		return 'default';
	}
	export let a = make();
	export let b = make();
</script>

<p>{a} {b}</p>
