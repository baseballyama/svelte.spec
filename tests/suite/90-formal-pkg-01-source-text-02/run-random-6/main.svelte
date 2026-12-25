<script>
	let x0 = $state(1);
	let x1 = $state(1);

	top0: {
		x1 = x0;
		x1 = x1;
		if (x0) {
			break top0;
		}
	}
	{
		if (5) {
			x1 = x0 + 9;
			console.log(0);
			console.log(x0);
		} else {
			console.log(x0 + 3);
			x0 = x0;
			x1 = x1;
		}
	}
	top2: {
		if (x1) {
			l2: $: if (x1) {
				break l2;
			}
		} else {
			if (x1) {
				break top2;
			}
		}
		{
			{
				{
					if (x0) {
						break top2;
					}
					x0 = x1;
					console.log(x0 + 7);
				}
				x1 = x0;
				if (x1) {
					break top2;
				}
			}
			console.log(9);
			if (3) {
				x0 = 9;
				if (x0) {
					break top2;
				}
				x0 = x0;
			} else {
				if (x1) {
					break top2;
				}
				x0 = x0 + 9;
				console.log(x1 + 0);
			}
		}
		{
			x1 = x1;
			x1 = x0 + 6;
			$: x0 = x1;
		}
	}
</script>

<button onclick={() => (x0 = 7)}>set</button>
<button onclick={() => (x1 = 7)}>set</button>
<p>{x0}</p>
<p>{x1}</p>
