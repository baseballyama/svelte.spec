<script>
	let visible = $state(false);

	function a() {
		console.log('a');
		return {};
	}

	function b() {
		console.log('b');
		return {};
	}

	let t = $state(a);
</script>

<button onclick={() => (visible = !visible)}>toggle</button>
<button onclick={() => (t = b)}>switch</button>

{#if visible}
	<p transition:t></p>
{/if}
