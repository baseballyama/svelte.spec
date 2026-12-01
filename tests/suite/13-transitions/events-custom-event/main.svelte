<script>
	let visible = $state(false);

	function t(node) {
		return { duration: 100 };
	}

	/** @param {Event} e */
	function log(e) {
		console.log(`${e.type} ${e instanceof CustomEvent} ${e.bubbles} ${e.cancelable} ${e.detail} ${$effect.tracking()}`);
	}
</script>

<button onclick={() => (visible = !visible)}>toggle</button>

<!-- svelte-ignore a11y_no_static_element_interactions -->
<div onintrostart={() => console.log('bubbled')} onoutroend={() => console.log('bubbled')}>
	{#if visible}
		<p transition:t onintrostart={log} onintroend={log} onoutrostart={log} onoutroend={log}></p>
	{/if}
</div>
