<script>
	let x0 = $state(2);
	let x1 = $state(0);

	top0: {
		{
			x0 = 9;
			{
				if (9) {
					if (x1) {
						break top0;
					}
				} else {
					x1 = 4;
				}
				console.log(0);
				console.log(1);
			}
			if (x1) {
				break top0;
			}
		}
		console.log(2);
		console.log(x1);
	}
	{
		l2: $: x1 = x1;
	}
	top2: {
		{
			x0 = x0;
			if (x0) {
				x1 = 4;
			} else {
				$: x1 = x0;
			}
			x0 = 3;
		}
		$: {
			x0 = 1;
			if (x0) {
				console.log(x1);
			} else {
				console.log(x1);
			}
			{
				console.log(1);
				if (x0) {
					break $;
				}
				console.log(x0);
			}
		}
		console.log(x1);
	}
</script>

<button onclick={() => (x0 = 6)}>set</button>
<button onclick={() => (x1 = 4)}>set</button>
<p>{x0}</p>
<p>{x1}</p>
