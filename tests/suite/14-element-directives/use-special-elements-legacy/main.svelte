<svelte:options runes={false} />

<script>
	let container;
	function listen(node, [type, text]) {
		function handler() {
			const div = document.createElement('div');
			div.className = 'tooltip';
			div.textContent = text;
			container.appendChild(div);
		}
		node.addEventListener(type, handler);
		return { destroy: () => node.removeEventListener(type, handler) };
	}
</script>

<svelte:body use:listen={['mouseenter', 'body']} />
<svelte:document use:listen={['visibilitychange', 'document']} />
<svelte:window use:listen={['resize', 'window']} />
<div bind:this={container}></div>
