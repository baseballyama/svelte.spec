<script>
	let x0 = $state(0);
	let x1 = $state(2);

	top0: {
		console.log(x0);
		{
			{
				if (x0 + 5) {
					console.log(x1 + 1);
				} else {
					console.log(x0);
				}
				{
					if (x1) {
						break top0;
					}
					x1 = x0 + 1;
					x1 = x1;
				}
				if (0) {
					if (x0) {
						break top0;
					}
				} else {
					console.log(x1 + 5);
				}
			}
			{
				if (x1) {
					break top0;
				}
				$: x0 = 0;
				x1 = 7;
			}
			l2: if (x1) {
				x1 = 5;
			} else {
				x0 = x0;
			}
		}
		if (x1 + 6) {
			if (x1) {
				break top0;
			}
			x0 = x0;
			if (x0) {
				break top0;
			}
		} else {
			console.log(x1);
			if (x0) {
				break top0;
			}
			if (x1) {
				break top0;
			}
		}
	}
	{
		l2: $: console.log(7);
	}
	top2: {
		if (x0) {
			if (x1) {
				break top2;
			}
			x0 = 5;
			if (x0) {
				break top2;
			}
		} else {
			console.log(x0);
		}
		{
			x1 = 3;
			{
				{
					if (x1) {
						break top2;
					}
					x1 = 8;
					console.log(x0);
				}
				if (x0) {
					break top2;
				}
				$: if (x0) {
					break top2;
				}
			}
			if (x1) {
				break top2;
			}
		}
		{
			if (1) {
				console.log(x1);
			} else {
				console.log(9);
			}
			console.log(x0 + 8);
			console.log(x0);
		}
	}
</script>

<button onclick={() => (x0 = 4)}>set</button>
<button onclick={() => (x1 = 4)}>set</button>
<p>{x0}</p>
<p>{x1}</p>
