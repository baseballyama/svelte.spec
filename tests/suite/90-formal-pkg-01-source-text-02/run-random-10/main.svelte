<script>
	let x0 = $state(0);
	let x1 = $state(1);

	top0: {
		{
			l2: {
				if (x1) {
					break top0;
				}
				console.log(x1);
				console.log(x1 + 9);
			}
			{
				$: console.log(0);
				if (x1) {
					if (x1) {
						break top0;
					}
				} else {
					if (x1) {
						break top0;
					}
				}
				{
					x1 = x1;
					x1 = x1;
					x0 = 9;
				}
			}
			l2: {
				console.log(6);
				if (x1) {
					break top0;
				}
				console.log(x0 + 0);
			}
		}
		if (x1) {
			break top0;
		}
		x1 = 6;
	}
	{
		console.log(2);
	}
	top2: {
		$: x0 = 2;
		x1 = x1;
		if (x0) {
			console.log(8);
		} else {
			console.log(x0);
			console.log(x1 + 6);
			if (x0) {
				break top2;
			}
		}
	}
</script>

<button onclick={() => (x0 = 4)}>set</button>
<button onclick={() => (x1 = 4)}>set</button>
<p>{x0}</p>
<p>{x1}</p>
