<script>
	function f(x) {
		switch (x) {
			case 1:
				let s = $state(0);
				s++;
				return s;
		}
	}

	const out = f(1);
</script>

<p>{out}</p>
