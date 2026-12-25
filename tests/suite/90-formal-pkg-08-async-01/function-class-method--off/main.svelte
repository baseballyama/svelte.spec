<script>
	const p = Promise.resolve(1);
	class A {
		async m() {
			await p;
		}
	}
	new A();
</script>

<p>x</p>
