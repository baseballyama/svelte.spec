<script module>
	let v = $state(0);
	v = 1;
	function f() {
		return v;
	}
	const g = (x) => x + v;
	class A {
		x = () => v;
		m() {
			return v;
		}
		get y() {
			return v;
		}
	}
	const d = $derived.by(() => v);
	const e = $derived(v + 1);
	$effect.root(() => {
		console.log(v);
	});
</script>
