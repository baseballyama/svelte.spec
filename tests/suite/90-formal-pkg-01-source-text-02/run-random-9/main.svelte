<script>
	let x0 = $state(1);
	let x1 = $state(1);

	top0: {
		{
			x1 = x1;
			l2: {
				x0 = 6;
				if (x0) {
					break l2;
				}
				if (x0) {
					break top0;
				}
			}
			{
				{
					console.log(x1);
					x0 = x0;
					console.log(4);
				}
				$: console.log(5);
				console.log(x0);
			}
		}
		if (x0) {
			break top0;
		}
		if (x1) {
			break top0;
		}
	}
	{
		x0 = x1;
	}
	top2: {
		if (x0) {
			break top2;
		}
		{
			l2: if (x0) {
				break l2;
			}
			{
				{
					console.log(x0);
					console.log(x1);
					console.log(x0);
				}
				if (x1 + 1) {
					if (x0) {
						break top2;
					}
				} else {
					if (x1) {
						break top2;
					}
				}
				console.log(x0);
			}
			if (x0 + 1) {
				x0 = x0;
			} else {
				if (x1) {
					console.log(3);
				} else {
					if (x0) {
						break top2;
					}
				}
			}
		}
		console.log(6);
	}
</script>

<button onclick={() => (x0 = 6)}>set</button>
<button onclick={() => (x1 = 4)}>set</button>
<p>{x0}</p>
<p>{x1}</p>
