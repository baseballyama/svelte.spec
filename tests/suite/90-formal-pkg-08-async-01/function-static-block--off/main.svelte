<script>
	const p = Promise.resolve(1);
	class A {
		static {
			(async () => await p)();
		}
	}
	new A();
</script>

<p>x</p>
