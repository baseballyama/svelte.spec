<script>
	let n = $state(0);

	function f() {
		$inspect.trace((console.log(`label ${typeof n} ${n}`), 'f'));
	}

	function go() {
		n++;
		f();
	}
</script>

<button onclick={go}>go</button>
<p>{n}</p>
