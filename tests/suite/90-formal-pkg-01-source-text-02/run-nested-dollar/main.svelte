<script>
	let x0 = $state(1);

	{
		$: {
			console.log(x0);
			if (x0) {
				break $;
			}
			console.log(7);
		}
		console.log(8);
	}
</script>

<button onclick={() => (x0 = 5)}>set</button>
<button onclick={() => (x0 = 0)}>set</button>
<p>{x0}</p>
