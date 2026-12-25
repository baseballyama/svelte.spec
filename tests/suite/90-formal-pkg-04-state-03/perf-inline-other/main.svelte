<script>
	class C {}
	const D = class {};
	const a = [new C(), new D(), class {}, () => class E {}];
	function f() {
		const F = class {};
		return [new F(), class {}];
	}
	const b = new (f())(class {});
</script>
