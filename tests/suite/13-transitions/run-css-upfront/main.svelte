<script>
	let visible = $state(false);
	let calls = 0;

	function t(node) {
		return {
			duration: 100,
			css: (t, u) => {
				calls += 1;
				return `opacity: ${t}`;
			}
		};
	}

	export function count() {
		return calls;
	}
</script>

<button onclick={() => (visible = !visible)}>toggle</button>

{#if visible}
	<p transition:t></p>
{/if}
