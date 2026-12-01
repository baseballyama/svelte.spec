<script>
	let visible = $state(false);
	let duration = $state(100);

	function t(node, params, { direction }) {
		console.log(`fn ${params.duration}`);
		return { duration: params.duration, css: (t) => `opacity: ${t}` };
	}
</script>

<button onclick={() => (visible = !visible)}>toggle</button>
<button onclick={() => (duration = 200)}>slow</button>

{#if visible}
	<p transition:t={{ duration }}></p>
{/if}
