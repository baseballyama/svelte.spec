<script>
	let v0 = $state({});
	let v1 = $state({});
	let v2 = $state({});
	let v3 = $state({});
	let v4 = $state({});
	let v5 = $state({});
	let v6 = $state({});
	let v7 = $state({});
	let v8 = $state({});
	let v9 = $state({});
	let v10 = $state({});
	function setv0() {
		v0 = {};
	}
	function setv1() {
		v1 ??= {};
	}
	function setv2() {
		v2++;
	}
	function setv3() {
		[v3] = [{}];
	}
	function setv4() {
		({ a: v4 } = { a: {} });
	}
	function setv5() {
		[...v5] = [{}];
	}
	function setv6() {
		[v6 = {}] = [];
	}
	function setv7() {
		const fv7 = () => (v7 = {});
	}
	console.log(v0);
	console.log(v1);
	console.log(v2);
	console.log(v3);
	console.log(v4);
	console.log(v5);
	console.log(v6);
	console.log(v7);
	console.log(v8);
	console.log(v9);
	console.log(v10);
</script>

<input bind:value={v8} />
<p bind:this={v9}></p>
<button onclick={() => (v10 = {})}>x</button>
