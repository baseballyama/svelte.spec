<script>
	class A {
		x = $state(0);
		static x = 1;
	}
	const a = new A();
</script>

<p>{a.x} {A.x}</p>
