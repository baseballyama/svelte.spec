<script>
	/** @type {(value: string) => void} */
	let resolve;
	let promise = $state(new Promise((r) => (resolve = r)));

	function t(node, params, { direction }) {
		console.log(`${node.textContent} ${direction}`);
		return { duration: 100 };
	}
</script>

<button onclick={() => resolve('done')}>resolve</button>
<button onclick={() => (promise = new Promise((r) => (resolve = r)))}>new</button>

{#await promise}
	<p transition:t>pending</p>
{:then v}
	<p transition:t>{v}</p>
{/await}
