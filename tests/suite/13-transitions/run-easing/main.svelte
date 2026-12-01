<script>
	let visible = $state(false);

	function t(node) {
		return {
			duration: 100,
			easing: (p) => p * p,
			tick: (t, u) => console.log(`${t} ${u}`)
		};
	}

	function step(node) {
		return {
			duration: 100,
			easing: (p) => (p < 0.5 ? 0 : 1),
			css: (t, u) => {
				console.log(`css ${t} ${u}`);
				return `opacity: ${t}`;
			}
		};
	}
</script>

<button onclick={() => (visible = !visible)}>toggle</button>

{#if visible}
	<p in:t></p>
	<span in:step></span>
{/if}
