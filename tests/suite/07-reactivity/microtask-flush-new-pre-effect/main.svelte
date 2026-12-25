<script>
	let count = $state(0);
	$effect.pre(() => {
		console.log('existing ' + count);
	});
	function go() {
		count = 1;
		$effect.root(() => {
			$effect.pre(() => {
				console.log('new pre ' + count);
			});
			$effect(() => {
				console.log('new user ' + count);
			});
		});
		console.log('end ' + document.querySelector('p').textContent);
	}
</script>

<button onclick={go}>go</button>
<p>{count}</p>
