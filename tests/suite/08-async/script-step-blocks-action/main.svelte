<script>
	await new Promise((r) => setTimeout(r));

	function run(_, arg) {
		console.log(arg);
	}

	let value = $state('ready');
</script>

<div use:run={value}></div>
