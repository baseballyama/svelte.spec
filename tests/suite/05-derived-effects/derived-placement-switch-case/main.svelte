<script>
	function f(x) {
		switch (x) {
			case 1:
				const d = $derived(x * 2);
				return d;
		}
	}

	const out = f(1);
</script>

<p>{out}</p>
