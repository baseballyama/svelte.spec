<script>
	let x0 = $state(0);
	let x1 = $state(1);

	top0: {
		{
			console.log(1);
			l2: $: x0 = x1;
			console.log(x1);
		}
		{
			{
				if (0) {
					if (x1) {
						break top0;
					}
				} else {
					x0 = x1;
				}
				if (x0) {
					console.log(x1 + 7);
				} else {
					console.log(x1);
				}
				x0 = 4;
			}
			console.log(x0);
			{
				{
					console.log(9);
					x1 = x0;
					console.log(x0);
				}
				$: x1 = x0;
				{
					console.log(x1);
					x1 = 9;
					console.log(3);
				}
			}
		}
		{
			if (x0) {
				console.log(x1);
			} else {
				if (x0) {
					break top0;
				}
			}
			{
				x1 = x1;
				x1 = x1;
				console.log(x0);
			}
			x1 = x0;
		}
	}
	{
		{
			console.log(0);
			if (x0 + 4) {
				console.log(0);
			} else {
				console.log(x0);
			}
			{
				x0 = x1 + 1;
				x0 = x1 + 6;
				console.log(x0);
			}
		}
	}
	top2: {
		{
			console.log(8);
			console.log(x0);
			if (x1) {
				console.log(2);
				console.log(x0);
				if (x0) {
					break top2;
				}
			} else {
				x1 = 4;
				console.log(x1);
				x1 = x1 + 6;
			}
		}
		{
			console.log(7);
			if (x1 + 8) {
				x0 = x0;
			} else {
				x1 = 7;
			}
			x1 = 7;
		}
		l2: $: x1 = 5;
	}
</script>

<button onclick={() => (x0 = 4)}>set</button>
<button onclick={() => (x1 = 3)}>set</button>
<p>{x0}</p>
<p>{x1}</p>
