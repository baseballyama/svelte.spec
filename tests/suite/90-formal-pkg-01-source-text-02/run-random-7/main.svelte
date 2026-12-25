<script>
	let x0 = $state(2);
	let x1 = $state(0);

	top0: {
		$: console.log(x1);
		x1 = x1 + 9;
		if (x0) {
			break top0;
		}
	}
	{
		x0 = x0;
	}
	top2: {
		x0 = x0;
		if (x0) {
			break top2;
		}
		l2: $: x1 = x1 + 0;
	}
</script>

<button onclick={() => (x0 = 6)}>set</button>
<button onclick={() => (x1 = 6)}>set</button>
<p>{x0}</p>
<p>{x1}</p>
