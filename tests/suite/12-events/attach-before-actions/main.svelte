<script>
	function focus(node) {
		node.focus();
	}
	function ping(node) {
		node.dispatchEvent(new CustomEvent('ping'));
	}
</script>

<input onfocus={() => console.log('focus')} use:focus />
<p onping={() => console.log('ping')} {@attach ping}></p>
