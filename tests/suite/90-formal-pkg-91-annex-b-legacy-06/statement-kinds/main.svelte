<script>
	let n = 0;
	let a = 0;
	let o = { 0: 1 };
	function g() {
		return a + o[0];
	}
	function f() {
		console.log(1, n);
		a += 10;
	}
	const t = () => {
		console.log('T', 0);
		return '';
	};
	$: if (n < 1) {
		console.log(2, 0);
	} else {
		if (o[n]) {
			console.log(3, 0);
		} else {
			console.log(4, o[n]);
		}
	}
	$: for (let i = 0; i < 3; i++) {
		if (1 < n) {
			break;
		}
		o[0] += 1;
		n++;
		console.log(5, n);
	}
	$: {
		a = n;
		f();
		(() => {
			a++;
			console.log(6, a);
		})();
		console.log(7, g());
	}
	$: {
		const v = n + 1;
		{
			console.log(8, v);
		}
		n = v;
	}
</script>

<p>{t()}</p>
<i>{n}</i>
<i>{a}</i>
<i>{o[0]}</i>
<button id="e0" on:click={() => {
	n = 0;
}}>0</button>
<button id="e1" on:click={() => {
	n = 5;
}}>1</button>
<button id="e2" on:click={() => {
	o[5]++;
}}>2</button>
