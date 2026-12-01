<script>
	let show = $state(false);
</script>

<button onclick={() => (show = true)}>show</button>
<h1>h</h1>{#if show}<h2>x</h2>{/if}<p>p</p>

<style>
h1 + p { color: red; }
h1 ~ p { font-weight: bold; }
</style>
