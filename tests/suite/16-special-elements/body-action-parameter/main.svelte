<script>
	let container;
	function tooltip(node, text) {
		let tip = null;
		const enter = () => {
			tip = document.createElement('div');
			tip.textContent = text;
			container.appendChild(tip);
		};
		const leave = () => {
			tip?.remove();
			tip = null;
		};
		node.addEventListener('mouseenter', enter);
		node.addEventListener('mouseleave', leave);
		return {
			destroy() {
				node.removeEventListener('mouseenter', enter);
				node.removeEventListener('mouseleave', leave);
			}
		};
	}
</script>

<svelte:body use:tooltip={'Perform an Action'} />
<div bind:this={container}></div>
