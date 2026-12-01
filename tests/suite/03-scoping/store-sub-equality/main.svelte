<script>
	const obj = { a: 1 };
	let emitObj;
	let emitPrim;
	const o = {
		subscribe(fn) {
			emitObj = fn;
			fn(obj);
			return () => {};
		}
	};
	const p = {
		subscribe(fn) {
			emitPrim = fn;
			fn(1);
			return () => {};
		}
	};
	$effect(() => {
		console.log('obj', $o.a);
	});
	$effect(() => {
		console.log('prim', $p);
	});
</script>

<button onclick={() => emitObj(obj)}>obj</button>
<button onclick={() => emitPrim(1)}>prim</button>
<button onclick={() => emitPrim(NaN)}>nan</button>
