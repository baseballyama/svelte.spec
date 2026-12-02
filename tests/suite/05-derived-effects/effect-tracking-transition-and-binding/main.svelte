<script>
	let visible = $state(false);
	let bar = $state('');

	const foo = {
		set bar(v) {
			console.log('setter', $effect.tracking());
			bar = v;
		},
		get bar() {
			return bar;
		}
	};

	function customTransition() {
		console.log('transition', $effect.tracking());
		return {};
	}
</script>

<button onclick={() => (visible = !visible)}>toggle</button>
<input bind:value={foo.bar} />

{#if visible}
	<div transition:customTransition>clicks</div>
{/if}
