<script>
	let visible = $state(false);

	const none = () => undefined;
	const nil = () => null;
	const empty = () => ({});

	/** @param {string} name */
	function log(name) {
		return {
			onintrostart: () => console.log(`${name} introstart`),
			onintroend: () => console.log(`${name} introend`),
			onoutrostart: () => console.log(`${name} outrostart`),
			onoutroend: () => console.log(`${name} outroend`)
		};
	}
</script>

<button onclick={() => (visible = !visible)}>toggle</button>

{#if visible}
	<p transition:none {...log('undefined')}></p>
	<p transition:nil {...log('null')}></p>
	<p transition:empty {...log('empty')}></p>
{/if}
