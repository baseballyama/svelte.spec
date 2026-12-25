<script>
	let x0 = $state(2);
	let x1 = $state(1);

	top0: {
		{
			console.log(x1);
			{
				if (x0) {
					if (x0) {
						break top0;
					}
				} else {
					if (x1) {
						break top0;
					}
				}
				$: console.log(x0 + 4);
				{
					x1 = 2;
					if (x1) {
						break top0;
					}
					console.log(6);
				}
			}
			console.log(2);
		}
		$: {
			if (x1) {
				break $;
			}
			if (x1) {
				if (x0) {
					break top0;
				}
			} else {
				console.log(x1 + 9);
			}
			console.log(x1);
		}
		console.log(x0 + 9);
	}
	{
		console.log(x1);
	}
	top2: {
		if (x1) {
			break top2;
		}
		$: l2: console.log(x0);
		console.log(8);
	}
</script>

<button onclick={() => (x0 = 3)}>set</button>
<button onclick={() => (x1 = 5)}>set</button>
<p>{x0}</p>
<p>{x1}</p>
