<script>
	let x0 = $state(1);
	let x1 = $state(1);

	top0: {
		x1 = x1;
		if (x1) {
			break top0;
		}
		l2: {
			x1 = x0;
			if (x0) {
				break l2;
			}
			x0 = 6;
		}
	}
	{
		if (6) {
			console.log(3);
		} else {
			console.log(x0 + 2);
			x1 = x1;
			console.log(x0);
		}
	}
	top2: {
		if (2) {
			if (x1) {
				break top2;
			}
		} else {
			if (0) {
				console.log(x1);
			} else {
				if (x0) {
					break top2;
				}
				if (x1) {
					break top2;
				}
				if (x1) {
					break top2;
				}
			}
		}
		if (x1) {
			break top2;
		}
		{
			console.log(x0);
			console.log(x1);
			if (6) {
				console.log(x0);
			} else {
				if (x1) {
					break top2;
				}
			}
		}
	}
</script>

<button onclick={() => (x0 = 3)}>set</button>
<button onclick={() => (x1 = 6)}>set</button>
<p>{x0}</p>
<p>{x1}</p>
