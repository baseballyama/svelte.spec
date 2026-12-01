<script>
	let on = $state(false);
</script>

<button onclick={() => (on = true)}>on</button>
<div><span class:k={on}>x</span></div>

<style>
div:has(.k) { color: red; }
</style>
