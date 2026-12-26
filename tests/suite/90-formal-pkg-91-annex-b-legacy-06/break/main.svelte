<script>
	let n = 0;
	let a = 0;
	const t = () => {
		console.log('T', 0);
		return '';
	};
	$: {
		console.log(1, n);
		if (n < 1) {
			{
				const v = 5;
				a = v;
				break $;
			}
			console.log(99, 0);
		}
		console.log(2, n);
	}
	$: {
		for (let i = 0; i < 2; i++) {
			break;
		}
		console.log(3, n);
		break $;
		console.log(98, 0);
		a = 77;
	}
	$: if (n < 2) {
		{
			break $;
		}
	} else {
		console.log(4, n);
	}
	$: console.log(5, a);
</script>

<p>{t()}</p>
<i>{n}</i>
<i>{a}</i>
<button id="e0" on:click={() => {
	n++;
}}>0</button>
<button id="e1" on:click={() => {
	n++;
}}>1</button>
<button id="e2" on:click={() => {
	n = 0;
}}>2</button>
