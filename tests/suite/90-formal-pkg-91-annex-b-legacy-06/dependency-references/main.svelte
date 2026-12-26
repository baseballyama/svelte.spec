<script>
	let a = 1;
	let k = 0;
	let c = 1;
	let o = { 0: 1, 1: 2 };
	let q = { 0: 1, 1: 0 };
	function g() {
		return a;
	}
	const t = () => {
		console.log('T', 0);
		return '';
	};
	$: console.log(1, g());
	$: {
		const h0 = () => {
			console.log(99, a);
		};
		console.log(2, 0);
	}
	$: {
		o[k] = 7;
		console.log(3, 0);
	}
	$: {
		o[k + 0] = 8;
		console.log(4, 0);
	}
	$: {
		c += 1;
		console.log(5, 0);
	}
	$: {
		const a = 3;
		console.log(6, a);
	}
	$: {
		o[q[k]] = 9;
		console.log(7, 0);
	}
	$: console.log(8, o[k]);
	$: (() => {
		console.log(9, k);
	})();
</script>

<p>{t()}</p>
<i>{a}</i>
<i>{k}</i>
<i>{c}</i>
<i>{o[0]}</i>
<i>{o[1]}</i>
<button id="e0" on:click={() => {
	a = 2;
}}>0</button>
<button id="e1" on:click={() => {
	k = 1;
}}>1</button>
<button id="e2" on:click={() => {
	c = 5;
}}>2</button>
<button id="e3" on:click={() => {
	q[0] = 1;
}}>3</button>
<button id="e4" on:click={() => {
	a = 2;
}}>4</button>
<button id="e5" on:click={() => {
	o[1]++;
}}>5</button>
