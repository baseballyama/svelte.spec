<script>
	function t(node) {
		console.log(`intro ${node.className}`);
		return {};
	}

	const p = new Promise((r) => setTimeout(() => r('template'), 5));
</script>

<div class="template">{await p}</div>
<p class="template-local" in:t></p>
{#if true}<p class="template-global" in:t|global></p>{/if}
