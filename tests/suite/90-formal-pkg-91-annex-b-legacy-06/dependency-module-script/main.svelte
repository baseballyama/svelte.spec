<script module>
	let m = 5;
	let k = 7;
</script>

<script>
	let a = 1;
	let b = 1;
	const t = () => {
		console.log('T', 0);
		return '';
	};
	$: console.log(1, m);
	$: console.log(2, m + b);
	$: m = a + 10;
	$: {
		console.log(3, k);
		b++;
	}
</script>

<p>{t()}</p>
<i>{a}</i>
<i>{b}</i>
<button id="e0" on:click={() => {
	a++;
}}>0</button>
<button id="e1" on:click={() => {
	b++;
}}>1</button>
<button id="e2" on:click={() => {
	m = 50;
	k = 60;
}}>2</button>
<button id="e3" on:click={() => {
	b++;
}}>3</button>
