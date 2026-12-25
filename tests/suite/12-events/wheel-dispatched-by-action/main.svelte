<script>
	function dispatch(node) {
		node.dispatchEvent(new Event('wheel'));
		node.dispatchEvent(new Event('scroll'));
		node.dispatchEvent(new Event('pointerenter'));
	}
</script>

<div
	onscroll={() => console.log('scroll')}
	onwheel={() => console.log('wheel')}
	onpointerenter={() => console.log('pointerenter')}
	use:dispatch
></div>
