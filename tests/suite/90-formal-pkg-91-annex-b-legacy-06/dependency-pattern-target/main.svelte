<script>
	let x = 1;
	let a = 0;
	let o = { 0: 0 };
	const t = () => {
		console.log('T', 0);
		return '';
	};
	$: [a, b, o[0]] = [x, 5, x + 1];
	$: console.log(1, a);
	$: d = x;
	$: console.log(2, d);
</script>

<p>{t()}</p>
<i>{a}</i>
<i>{b}</i>
<i>{d}</i>
<i>{o[0]}</i>
<button id="e0" on:click={() => {
	a = 9;
}}>0</button>
<button id="e1" on:click={() => {
	x = 2;
}}>1</button>
<button id="e2" on:click={() => {
	d = 9;
}}>2</button>
<button id="e3" on:click={() => {
	o[0] = 9;
}}>3</button>
