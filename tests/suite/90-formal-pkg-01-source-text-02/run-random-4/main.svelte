<script>
	let x0 = $state(1);
	let x1 = $state(0);

	top0: {
		$: {
			x0 = 0;
			{
				if (x1) {
					break top0;
				}
				if (x1) {
					break top0;
				}
				console.log(6);
			}
			console.log(x1 + 8);
		}
		if (7) {
			x1 = x1 + 8;
		} else {
			if (x1) {
				break top0;
			}
		}
		l2: {
			if (x1) {
				break l2;
			}
			if (x1) {
				break top0;
			}
			console.log(x0);
		}
	}
	{
		console.log(x1 + 7);
	}
	top2: {
		{
			{
				console.log(x1 + 9);
				console.log(x1);
				if (x0) {
					x1 = x1;
				} else {
					console.log(9);
				}
			}
			{
				if (x0) {
					break top2;
				}
				{
					if (x0) {
						break top2;
					}
					console.log(x1);
					console.log(x1);
				}
				{
					console.log(x1);
					console.log(x1);
					x1 = x0;
				}
			}
			x0 = 0;
		}
		x1 = x1;
		{
			{
				console.log(x0);
				if (x1) {
					break top2;
				}
				x1 = 7;
			}
			if (2) {
				x1 = 0;
			} else {
				console.log(2);
			}
			console.log(x0 + 2);
		}
	}
</script>

<button onclick={() => (x0 = 5)}>set</button>
<button onclick={() => (x1 = 6)}>set</button>
<p>{x0}</p>
<p>{x1}</p>
