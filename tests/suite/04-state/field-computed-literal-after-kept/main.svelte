<script>
	class A {
		x = $state(0);
		['x'] = 1;
	}
	const a = new A();
</script>

<p>{a.x}</p>
