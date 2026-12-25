<script>
	let visible = $state(false);

	function t() {
		return {
			delay: 50,
			duration: 100,
			easing: (p) => 0.25 + p / 2,
			css: (t, u) => {
				console.log(`css ${t} ${u}`);
				return `opacity: ${t}`;
			},
			tick: (t, u) => console.log(`tick ${t} ${u}`)
		};
	}
</script>

<button onclick={() => (visible = !visible)}>toggle</button>

{#if visible}
	<p in:t></p>
{/if}
