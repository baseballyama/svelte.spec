<script>
	/** @type {any} */
	let value = $state(null);
	const values = [undefined, 'undefined', 1, 0, false, true, {}, '', 'name'];
	let i = $state(0);
</script>

<button onclick={() => (value = values[i++])}>next</button>
<div class={value}></div>

<style>
	div { color: purple; }
</style>
