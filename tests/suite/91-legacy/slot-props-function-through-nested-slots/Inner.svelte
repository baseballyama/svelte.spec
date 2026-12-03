<script>
	export let b;
	function innerCall(a) {
		console.log(`a: ${a}, b: ${b}`);
	}
</script>

<slot name="inner_slot" {innerCall} />
