<script>
	let a = 0;
	let b = 0;
	let n = 0;
	function f() {
		a++;
	}
	const t = () => {
		console.log('T', 0);
		return '';
	};
	$: {
		console.log(1, a);
	}
	$: {
		console.log(2, n);
		f();
	}
	$: console.log(3, a + b);
</script>

<p>{t()}</p>
<i>{a}</i>
<i>{n}</i>
<button id="e0" on:click={() => {
	n++;
}}>0</button>
<button id="e1" on:click={() => {
	n++;
	a++;
}}>1</button>
<button id="e2" on:click={() => {
	b++;
}}>2</button>
