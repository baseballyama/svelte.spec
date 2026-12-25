<script>
	let x0 = $state(1);
	let x1 = $state(2);

	top0: {
		{
			x1 = 0;
			x0 = x0 + 7;
			{
				{
					x0 = x1;
					x0 = x1;
					console.log(x1 + 3);
				}
				$: if (x1) {
					break top0;
				}
				if (9) {
					if (x1) {
						break top0;
					}
				} else {
					x0 = x0;
				}
			}
		}
		{
			x0 = x0 + 3;
			l2: console.log(x0 + 5);
			x0 = x1;
		}
		{
			if (x0) {
				break top0;
			}
			if (x1) {
				console.log(x0);
			} else {
				x1 = 6;
			}
			console.log(x1);
		}
	}
	{
		l2: console.log(0);
	}
	top2: {
		{
			{
				{
					console.log(x0 + 9);
					console.log(x0);
					console.log(x1 + 3);
				}
				if (x0 + 1) {
					console.log(x1 + 8);
				} else {
					if (x0) {
						break top2;
					}
				}
				{
					x0 = x1 + 9;
					console.log(x1);
					if (x1) {
						break top2;
					}
				}
			}
			x0 = 1;
			if (x1) {
				if (x0) {
					console.log(3);
				} else {
					if (x0) {
						break top2;
					}
				}
			} else {
				if (x0) {
					break top2;
				}
				x0 = x0;
				console.log(x1 + 7);
			}
		}
		{
			console.log(x0);
			l2: {
				if (x1) {
					break top2;
				}
				if (x1) {
					break top2;
				}
				x0 = x0 + 5;
			}
			{
				if (1) {
					if (x0) {
						break top2;
					}
				} else {
					x1 = x1 + 4;
				}
				if (x0 + 8) {
					console.log(x1);
				} else {
					x0 = 1;
				}
				{
					console.log(x0);
					if (x0) {
						break top2;
					}
					x0 = x1 + 9;
				}
			}
		}
		if (x0 + 8) {
			x1 = x0;
			if (x1) {
				break top2;
			}
			x0 = x0;
		} else {
			if (x0) {
				break top2;
			}
		}
	}
</script>

<button onclick={() => (x0 = 4)}>set</button>
<button onclick={() => (x1 = 6)}>set</button>
<p>{x0}</p>
<p>{x1}</p>
