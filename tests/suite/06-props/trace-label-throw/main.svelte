<script>
	function label() {
		console.log('label');
		return 'f';
	}

	function f(fail) {
		$inspect.trace(label());
		if (fail) throw new Error('fail');
		return 1;
	}

	function run() {
		try {
			f(true);
		} catch {
			console.log('caught');
		}
		f(false);
	}
</script>

<button onclick={run}>run</button>
