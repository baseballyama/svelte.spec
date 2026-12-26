<script>
	let a = 0;
	let b = 0;
	let c = 0;
	let d = 0;
	let n = 1;
	const t = () => {
		console.log('T', 0);
		return '';
	};
	$: console.log(1, d);
	$: console.log(2, a + (b + d));
	$: {
		d = n;
		console.log(3, 0);
	}
	$: {
		b = n;
		console.log(4, 0);
	}
	$: {
		a = c + 1;
		console.log(5, 0);
	}
	$: {
		c = n;
		console.log(6, 0);
	}
</script>

<p>{t()}</p>
<i>{a}</i>
<i>{b}</i>
<i>{c}</i>
<i>{d}</i>
<button id="e0" on:click={() => {
	n++;
}}>0</button>
<button id="e1" on:click={() => {
	b = 7;
	c = 7;
}}>1</button>
