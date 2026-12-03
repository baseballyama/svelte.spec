<script>
	import Child from './Child.svelte';

	let show = $state(true);

	function t() {
		return { duration: 100 };
	}

	/** @param {Event} e */
	function log(e) {
		console.log(/** @type {Element} */ (e.target).className);
	}
</script>

<button onclick={() => (show = false)}>hide</button>

{#if show}
	<Child {t} {log} />
	{#if true}
		<svelte:element this="span" class="element-global" out:t|global onoutrostart={log}></svelte:element>
		<svelte:element this="span" class="element-local" out:t onoutrostart={log}></svelte:element>
	{/if}
{/if}
