<script>
	let n = $state(1);
	let other = $state(0);

	const make = () => {
		console.log('default ' + n);
		return n;
	};
</script>

<button onclick={() => n++}>n</button>
<button onclick={() => other++}>other</button>
<p>{#each [{}] as { a = make() }}{a}{a}{other}{/each}</p>
