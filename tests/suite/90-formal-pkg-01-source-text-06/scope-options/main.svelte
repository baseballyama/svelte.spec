<!-- svelte-ignore state_referenced_locally -->
<svelte:options runes />
<script>
	let a = $state(0);
	let b = a;
	class A {
		c = [a];
	}
	A;
</script>
{b}
