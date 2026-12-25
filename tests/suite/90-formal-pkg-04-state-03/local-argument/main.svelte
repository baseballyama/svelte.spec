<script>
	let v0 = $state(0);
	console.log(v0);
	let v1 = $state('a');
	console.log(v1);
	let v2 = $state(null);
	console.log(v2);
	let v3 = $state(/a/);
	console.log(v3);
	let v4 = $state(`a`);
	console.log(v4);
	let v5 = $state(-1);
	console.log(v5);
	let v6 = $state(1 + 1);
	console.log(v6);
	let v7 = $state(() => 1);
	console.log(v7);
	let v8 = $state(function () {});
	console.log(v8);
	let v9 = $state(undefined);
	console.log(v9);
	let v10 = $state.raw({});
	console.log(v10);
	let v11 = $state.raw();
	console.log(v11);
</script>
