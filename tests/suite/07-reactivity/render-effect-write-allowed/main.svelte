<script>
	let count = $state(0);
	let other = $state(0);
	const obj = {
		get v() {
			other = count + 1;
			return 'v';
		}
	};
</script>

<p>{obj.v} {count} {other}</p>
<button onclick={() => count++}>x</button>
