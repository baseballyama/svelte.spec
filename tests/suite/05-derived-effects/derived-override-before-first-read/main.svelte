<script>
	let n = $state(1);
	let d = $derived(n * 2);
	function assign() {
		d = 100;
		console.log(d);
	}
	function inc() {
		n++;
		console.log(d);
	}
</script>

<button onclick={assign}>assign</button>
<button onclick={inc}>inc</button>
