<script>
	let a = $state(1);
	var b = 1;
	function f() {}
	class C {}
	function g(p, [q] = []) {
		a = b = f = C = p = q = 1;
		a++, --b, (f ??= 1);
		[a, { x: b, ...f }, [C = 1], ...p] = [];
		for (a of []);
		for (b in {});
		try {} catch (e) {
			e = 1;
		}
	}
</script>

<button onclick={() => { a = b = f = C = 1; [a, ...b] = []; }}>x</button>

<input bind:value={a} /><div bind:this={b}></div>
