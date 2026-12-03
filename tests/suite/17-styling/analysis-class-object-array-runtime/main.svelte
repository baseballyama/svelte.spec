<script>
	let a = $state(false);
</script>

<button onclick={() => (a = true)}>a</button>
<p class={{ x: a }}>x</p>
<p class={[a && 'y', 'z']}>y</p>

<style>
	.x { color: red; }
	.y { font-weight: bold; }
	.z { font-style: italic; }
</style>
