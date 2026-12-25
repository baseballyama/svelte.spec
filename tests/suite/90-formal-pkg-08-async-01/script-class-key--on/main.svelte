<script>
	class A {
		[await Promise.resolve("k")]() {}
	}
	new A();
</script>

<p>x</p>
