<script>
	let result = '';
	function check(e) {
		result = String(e.defaultPrevented);
	}
</script>

<a href="#x" on:click|preventDefault={check}>link</a>
<p>{result}</p>
