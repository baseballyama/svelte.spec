<script>
	let visible = false;
	let things = ['a', 'b'];
	let status = 'waiting';

	function foo(node) {
		return { duration: 100 };
	}

	/** @param {Event} e */
	function log(e) {
		console.log(`${e.type} ${/** @type {HTMLElement} */ (e.target).textContent}`);
		status = e.type;
	}
</script>

<button on:click={() => (visible = !visible)}>toggle</button>
<p>{status}</p>
{#each things as thing}
	{#if visible}
		<span transition:foo on:introstart={log} on:introend={log} on:outrostart={log} on:outroend={log}>{thing}</span>
	{/if}
{/each}
