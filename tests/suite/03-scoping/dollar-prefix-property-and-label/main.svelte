<script>
	const o = { $x: 1 };
	class A {
		$y = 2;
	}
	$loop: for (;;) {
		break $loop;
	}
</script>

<p>{o.$x}{new A().$y}</p>
