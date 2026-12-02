<script module>
	function shared() {
		return 'module';
	}
	const label = shared();
</script>

<script>
	let count = $state(0);
	let shadowed = $state(0);
	function increment() {
		count += 1;
	}
	function shared() {
		shadowed += 1;
	}
</script>

<button class="a" onclick={increment} onmouseenter={increment}>{count}</button>
<button class="b" onclick={shared}>{label}{shadowed}</button>
