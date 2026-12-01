<script>
	let n = $state(0);
	let d = $derived(n * 2);
	let { a } = $derived({ a: n });
	class A {
		x = d;
	}
	let s = $state(d);
	let snap = $state.snapshot(d);
	$effect.root(d);
	console.log(a);
</script>

<p>{s} {snap} {new A().x}</p>
