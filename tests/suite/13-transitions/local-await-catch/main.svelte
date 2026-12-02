<script>
	/** @type {(e: Error) => void} */
	let reject;
	let promise = $state(new Promise((_, r) => (reject = r)));

	function t(node, params, { direction }) {
		console.log(`${node.className} ${direction}`);
		return { duration: 100 };
	}
</script>

<button onclick={() => reject(new Error('x'))}>reject</button>

{#await promise}
	<p class="pending" transition:t></p>
{:then}
	<p class="then" transition:t></p>
{:catch}
	<p class="catch" transition:t></p>
{/await}
