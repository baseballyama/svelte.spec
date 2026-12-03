<script>
	function clicker(node) {
		node.click();
	}
</script>

<button use:clicker onclick={() => console.log('use: click')}>a</button>
<button {@attach clicker} onclick={() => console.log('attach click')}>b</button>
<div onclick={() => console.log('div click')}>
	<span use:clicker></span>
</div>
