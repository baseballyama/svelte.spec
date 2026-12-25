<!-- svelte-ignore state_referenced_locally -->
x
<script>
	let s = $state(0);
	let a = s;
	class A {
		b = [s];
	}
	A;
</script>

{a}
