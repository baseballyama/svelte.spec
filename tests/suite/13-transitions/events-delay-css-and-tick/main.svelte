<script>
	function css(_) {
		return { delay: 100, duration: 100, css: (t) => `opacity: ${t}` };
	}

	function js(node) {
		return { delay: 100, duration: 100, tick: (t) => (node.dataset.t = String(t)) };
	}

	let visible = $state(false);

	/** @param {string} name */
	const log = (name) => ({
		onintrostart: () => console.log(`${name} introstart`),
		onintroend: () => console.log(`${name} introend`),
		onoutrostart: () => console.log(`${name} outrostart`),
		onoutroend: () => console.log(`${name} outroend`)
	});
</script>

<button onclick={() => (visible = !visible)}>toggle</button>

{#if visible}
	<p transition:css {...log('css')}>css</p>
	<p transition:js {...log('js')}>js</p>
{/if}
