<script module>
	let m = 1;
	export function g() {
		m = 2;
	}
</script>
<!-- c -->
<script>
	export let a;
	let d;
	let x;
	$: d = m;
	function f() {
		$: x = 1;
	}
	f();
</script>

{d}{x}
