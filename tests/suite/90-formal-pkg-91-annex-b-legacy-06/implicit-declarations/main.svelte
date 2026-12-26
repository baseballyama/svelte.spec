<script>
	let a = 1;
	let d = 0;
	let o = { 0: 0 };
	const t = () => {
		console.log('T', 0);
		return '';
	};
	$: console.log(1, x + y);
	$: x = a + 1;
	$: ({ y, z } = { y: a, z: x + 1 });
	$: [u, d, o[0]] = [a, 4, 5];
	$: console.log(2, u + (d + z));
	$: w = x;
</script>

<p>{t()}</p>
<i>{x}</i>
<i>{y}</i>
<i>{z}</i>
<i>{u}</i>
<i>{d}</i>
<i>{w}</i>
<i>{o[0]}</i>
<button id="e0" on:click={() => {
	a++;
}}>0</button>
<button id="e1" on:click={() => {
	x = 50;
}}>1</button>
<button id="e2" on:click={() => {
	y += 7;
}}>2</button>
<button id="e3" on:click={() => {
	w = 3;
}}>3</button>
