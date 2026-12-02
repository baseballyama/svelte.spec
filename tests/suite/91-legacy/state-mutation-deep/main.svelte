<script>
	let obj = { a: { b: { c: 1 } } };
	let arr = [1, 2, 3];
	let key = 1;
	function go() {
		obj.a.b.c = 2;
		arr[key] = 20;
	}
	function len() {
		arr.length = 1;
	}
</script>

<button on:click={go}>go</button>
<button on:click={len}>len</button>
<p>{obj.a.b.c} {arr.join(',')} {arr.length}</p>
