<script>
	let visible = $state(false);
	let count = $state(0);

	function t(node, params) {
		console.log(`fn ${$effect.tracking()} ${count}`);
		return {};
	}

	function params() {
		console.log(`params ${$effect.tracking()} ${count}`);
		return {};
	}
</script>

<button onclick={() => (visible = !visible)}>toggle</button>
<button onclick={() => count++}>count</button>

{#if visible}
	<p in:t={params()}></p>
{/if}
