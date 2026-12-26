<script module>
	let m = 1;
	export function g() {
		m = 2;
	}
</script>
<!-- svelte-ignore export_let_unused reactive_declaration_invalid_placement reactive_declaration_module_script_dependency -->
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
