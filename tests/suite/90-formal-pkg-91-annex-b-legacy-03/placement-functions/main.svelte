<script>
	let x = 0;
	function f() {
		$: x = 1;
	}
	const g = () => {
		$: x = 2;
	};
	class A {
		m() {
			$: x = 3;
		}
	}
</script>

<p>text</p>
