<svelte:options runes={true} />

<script module>
	function m() {
		return new (class {})();
	}
	const n = () => {
		return new (class A {})(1);
	};
	class S {
		static {
			new (class {})();
		}
		k() {
			return new (class {})();
		}
	}
</script>

<script>
	const a = new (class {})();
	if (a) {
		new (class extends Object {})();
	}
	const b = () => new (class {})();
</script>

{new (class {})()}
<button onclick={() => new (class {})()}>x</button>
