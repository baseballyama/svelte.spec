<script>
	let x0 = $state(2);
	let x1 = $state(2);

	top0: {
		{
			x0 = x0 + 2;
			x1 = 7;
			if (x1) {
				console.log(x1);
			} else {
				x1 = 7;
			}
		}
		{
			if (x1) {
				$: if (x0) {
					break $;
				}
			} else {
				if (x1) {
					break top0;
				}
			}
			if (x0) {
				break top0;
			}
			console.log(x0);
		}
		{
			{
				console.log(x0 + 8);
				x1 = x1;
				console.log(x1);
			}
			{
				x1 = x0;
				console.log(x1);
				console.log(x1);
			}
			if (x0) {
				break top0;
			}
		}
	}
	{
		x0 = x1;
	}
	top2: {
		x0 = x0;
		x1 = 7;
		l2: if (8) {
			x1 = x1 + 9;
		} else {
			console.log(x1);
		}
	}
</script>

<button onclick={() => (x0 = 3)}>set</button>
<button onclick={() => (x1 = 7)}>set</button>
<p>{x0}</p>
<p>{x1}</p>
