<script>
	export let a = 1;
	class A {
		async m() {
			await 1;
		}
	}
	new A();
</script>

<p>{a}</p>
