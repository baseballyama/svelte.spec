<script>
	let value = $state(0);
	function dark() {
		console.log('called');
		return false;
	}
	function get_class() {
		return value % 2 ? 'dark big' : 'dark small';
	}
</script>

<div class:dark={dark()} class={get_class()}></div>
<div class:extra={true} class={get_class()}></div>
<button onclick={() => value++}>{value}</button>
