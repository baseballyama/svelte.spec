<script>
	let x0 = $state(1);
	let x1 = $state(0);

	top0: {
		{
			{
				{
					console.log(x1 + 8);
					console.log(x0);
					console.log(x1 + 0);
				}
				x0 = x1;
				console.log(x0);
			}
			{
				{
					console.log(4);
					x1 = x0;
					if (x0) {
						break top0;
					}
				}
				{
					x1 = x0 + 6;
					if (x1) {
						break top0;
					}
					console.log(x0);
				}
				{
					x0 = 1;
					console.log(4);
					x1 = x0 + 9;
				}
			}
			l2: {
				x0 = x0;
				console.log(9);
				console.log(x1);
			}
		}
		if (8) {
			l2: if (x0 + 3) {
				console.log(x0);
			} else {
				console.log(x0 + 4);
			}
		} else {
			l2: if (1) {
				if (x1) {
					break top0;
				}
			} else {
				if (x0) {
					break l2;
				}
			}
		}
		{
			if (x1) {
				break top0;
			}
			x1 = 1;
			console.log(8);
		}
	}
	{
		console.log(x1);
	}
	top2: {
		console.log(x0 + 9);
		{
			console.log(x1);
			{
				if (x0) {
					break top2;
				}
				{
					if (x1) {
						break top2;
					}
					console.log(x0);
					if (x0) {
						break top2;
					}
				}
				{
					x1 = x0 + 0;
					if (x0) {
						break top2;
					}
					x1 = x0;
				}
			}
			{
				if (x1) {
					break top2;
				}
				{
					x0 = 5;
					console.log(3);
					if (x0) {
						break top2;
					}
				}
				console.log(x1 + 3);
			}
		}
		if (x0) {
			if (x0) {
				break top2;
			}
		} else {
			if (x1) {
				break top2;
			}
		}
	}
</script>

<button onclick={() => (x0 = 5)}>set</button>
<button onclick={() => (x1 = 6)}>set</button>
<p>{x0}</p>
<p>{x1}</p>
