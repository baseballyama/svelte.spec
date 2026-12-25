<script module>
	const a = new (class {
		x = 1;
	})();
	if (a) {
		new (class {})();
	}
	class S {
		x = new (class {})();
	}
	const b = () => new (class {})();
	function f(x = new (class {})()) {
		return x;
	}
</script>
