<script>
	function t(node) {
		console.log(`intro ${node.className}`);
		return {};
	}

	await new Promise((r) => setTimeout(r));
</script>

<div class="script">script</div>
<p class="script-local" in:t></p>
{#if true}<p class="script-global" in:t|global></p>{/if}
