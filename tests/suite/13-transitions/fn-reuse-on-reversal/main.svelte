<script>
	let visible = $state(false);
	let n = 0;

	function params() {
		n += 1;
		return { duration: 100 * n };
	}

	function t(node, params, { direction }) {
		console.log(`fn ${direction} ${params.duration}`);
		return { duration: params.duration, css: (t) => `opacity: ${t}` };
	}
</script>

<button onclick={() => (visible = !visible)}>toggle</button>

{#if visible}
	<p transition:t={params()}></p>
{/if}
