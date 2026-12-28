<script>
	let a = 1;
	let b = 10;
	let x;
	let z = 0;
	$: console.log(y);
	$: y = x + 1;
	$: x = a;
	$: x = b;
</script>

<button on:click={() => (a = 2)}>a</button>
<button on:click={() => (b = 20)}>b</button>
<button on:click={() => (z = 5)}>c</button>
<button on:click={() => { a = 3; b = 30; }}>d</button>
<p>{x}</p>
<p>{y}</p>
<p>{z}</p>
