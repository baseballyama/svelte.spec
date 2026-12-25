<script>
	let x0 = $state(0);
	let x1 = $state(2);

	top0: {
		$: if (1) {
			console.log(x1);
		} else {
			if (x0 + 1) {
				x1 = 2;
			} else {
				if (x0) {
					break $;
				}
			}
		}
		{
			{
				console.log(x0 + 3);
				{
					x0 = x1 + 2;
					console.log(x0);
					if (x0) {
						break top0;
					}
				}
				if (x0) {
					break top0;
				}
			}
			console.log(9);
			x1 = 8;
		}
		{
			{
				if (x1) {
					break top0;
				}
				if (x0) {
					break top0;
				}
				console.log(5);
			}
			$: x0 = x1;
			{
				x0 = 3;
				console.log(7);
				console.log(x1 + 1);
			}
		}
	}
	{
		l2: if (x1) {
			break l2;
		}
	}
	top2: {
		$: if (x1) {
			console.log(x1 + 3);
			if (x0) {
				break top2;
			}
			console.log(x1);
		} else {
			if (x0) {
				break top2;
			}
			if (x0) {
				break top2;
			}
			console.log(x0 + 7);
		}
		x0 = x0;
		if (x0) {
			break top2;
		}
	}
</script>

<button onclick={() => (x0 = 7)}>set</button>
<button onclick={() => (x1 = 4)}>set</button>
<p>{x0}</p>
<p>{x1}</p>
