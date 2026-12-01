<script>
	let a = 1;
	var b = 1;
	function f() {}
	class C {}
	function g() {
		a = 2;
		b = 2;
		f = () => {};
		C = class {};
		globalThis.notDeclared = 1;
	}
	const x = 1;
	function h(x) {
		x = 2;
	}
</script>

<p>{typeof g}{typeof h}</p>
