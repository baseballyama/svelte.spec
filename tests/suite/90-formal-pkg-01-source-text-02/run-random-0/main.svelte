<script>
	let x0 = $state(1);
	let x1 = $state(1);

	top0: {
		if (x0 + 4) {
			console.log(x0);
		} else {
			l2: console.log(x0);
		}
		{
			if (x1) {
				if (x1) {
					break top0;
				}
			} else {
				$: console.log(x1);
			}
			x0 = x1;
			if (1) {
				if (x1) {
					break top0;
				}
				if (x1) {
					break top0;
				}
				x1 = x0 + 0;
			} else {
				if (0) {
					console.log(x1 + 3);
				} else {
					console.log(0);
				}
			}
		}
		if (x1) {
			break top0;
		}
	}
	{
		x1 = 2;
	}
	top2: {
		{
			{
				x1 = 3;
				{
					if (x1) {
						break top2;
					}
					x1 = 0;
					x0 = x1;
				}
				x1 = x1;
			}
			l2: if (x0) {
				break l2;
			}
			{
				{
					if (x1) {
						break top2;
					}
					console.log(x0 + 6);
					x0 = x1 + 3;
				}
				if (x1) {
					console.log(3);
				} else {
					console.log(7);
				}
				if (x0) {
					break top2;
				}
			}
		}
		if (x0) {
			break top2;
		}
		x0 = x0;
	}
</script>

<button onclick={() => (x0 = 5)}>set</button>
<button onclick={() => (x1 = 6)}>set</button>
<p>{x0}</p>
<p>{x1}</p>
