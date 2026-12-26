<script>
	let show = $state(true);

	function t(node, params) {
		return params;
	}

	const log = (e) => console.log(e.type + ' ' + e.target.className);
</script>

<button onclick={() => (show = false)}>hide</button>

{#if show}
	<p class="delayed" out:t={{ delay: 50, duration: 50 }} onoutrostart={log} onoutroend={log}></p>
{/if}
{#if show}
	<p class="long" out:t={{ duration: 100 }} onoutrostart={log} onoutroend={log}></p>
{/if}
