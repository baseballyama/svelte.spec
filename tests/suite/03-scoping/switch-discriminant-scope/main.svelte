<script>
	let x = $state(1);
	let result = $state('none');

	function run() {
		x += 1;
		switch (x) {
			case 2:
				let x = 'inner';
				result = x;
		}
	}
</script>

<button onclick={run}>{x} {result}</button>
