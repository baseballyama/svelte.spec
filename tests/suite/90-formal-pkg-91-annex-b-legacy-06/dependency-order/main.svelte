<script>
	let o = { 0: 0, 1: 0, 2: 0 };
	let x = 0;
	let y = 0;
	let z = 0;
	let n = 1;
	const t = () => {
		console.log('T', 0);
		return '';
	};
	$: {
		o[x] = 1;
		console.log(1, y + x);
		console.log(1, z);
	}
	$: {
		z = n + 3;
		console.log(4, 0);
	}
	$: {
		y = n + 2;
		console.log(3, 0);
	}
	$: {
		x = n;
		console.log(2, 0);
	}
</script>

<p>{t()}</p>
<i>{x}</i>
<i>{y}</i>
<i>{z}</i>
<button id="e0" on:click={() => {
	n++;
}}>0</button>
