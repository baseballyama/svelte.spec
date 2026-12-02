<script>
	let zero = 0;
	let nil = null;
	let undef = undefined;
	let str = 'x';
	function f() {}
	let fn = f;
	$: console.log('zero', zero);
	$: console.log('nil', nil);
	$: console.log('undef', undef);
	$: console.log('str', str);
	$: console.log('fn', typeof fn);
</script>

<button on:click={() => (zero = -0)}>zero</button>
<button on:click={() => { nil = null; undef = undefined; str = 'x'; }}>same</button>
<button on:click={() => (fn = f)}>fn</button>
