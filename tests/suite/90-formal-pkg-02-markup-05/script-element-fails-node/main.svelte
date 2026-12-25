<!-- svelte-ignore state_referenced_locally -->
<p>x</p>
<script>
	let s = $state(0);
	let a = s;
	class A {
		b = [s];
	}
	A;
</script>
<!-- svelte-ignore state_referenced_locally -->
{a}
