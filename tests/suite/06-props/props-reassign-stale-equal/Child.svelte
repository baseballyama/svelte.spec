<script>
	let { b, change } = $props();

	function go() {
		change();
		b = 1;
		console.log(b);
	}
</script>

<button onclick={go}>{b}</button>
