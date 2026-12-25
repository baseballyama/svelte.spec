<script>
	const o = {};
	let r = 1;
	r = 2;
	let n;
	const f = () => 1;
	function g() {}
	let v0 = $state();
	console.log(v0);
	let v1 = $state({});
	console.log(v1);
	let v2 = $state([]);
	console.log(v2);
	let v3 = $state(f());
	console.log(v3);
	let v4 = $state(new Map());
	console.log(v4);
	let v5 = $state(o.x);
	console.log(v5);
	let v6 = $state(o);
	console.log(v6);
	let v7 = $state(r);
	console.log(v7);
	let v8 = $state(n);
	console.log(v8);
	let v9 = $state(g);
	console.log(v9);
	let v10 = $state(1 && 2);
	console.log(v10);
	let v11 = $state(f ? 1 : 2);
	console.log(v11);
	let v12 = $state((0, 1));
	console.log(v12);
	let v13 = $state(class {});
	console.log(v13);
	let { p, q: [s] } = $state({ q: [1] });
	console.log(p, s);
</script>
