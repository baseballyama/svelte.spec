<script>
	let x0 = $state(1);
	let x1 = $state(2);

	top0: {
		if (x1) {
			break top0;
		}
		$: l2: console.log(6);
		x1 = x1 + 1;
	}
	{
		x1 = x1 + 6;
	}
	top2: {
		x1 = x1 + 4;
		if (x1) {
			break top2;
		}
		{
			{
				if (x0) {
					break top2;
				}
				x1 = x0;
				if (x1) {
					break top2;
				}
			}
			$: console.log(x0 + 1);
			{
				x1 = 2;
				x0 = x1;
				if (x1) {
					break top2;
				}
			}
		}
	}
</script>

<button onclick={() => (x0 = 5)}>set</button>
<button onclick={() => (x1 = 4)}>set</button>
<p>{x0}</p>
<p>{x1}</p>
