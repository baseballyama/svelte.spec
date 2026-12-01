<script>
	let count = $state(0);
	function a(node, value) {
		console.log('called', value);
		const payload = {
			update(v) {
				console.log('update', v, this === payload, arguments.length);
			}
		};
		return payload;
	}
</script>

<button onclick={() => count++}>inc</button>
<div use:a={count * 10}></div>
