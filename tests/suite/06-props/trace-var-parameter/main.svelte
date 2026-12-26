<script>
	function f(a) {
		$inspect.trace('f');
		var a;
		return a;
	}
</script>

<button onclick={() => console.log(`result ${f(5)}`)}>go</button>
