<script>
	import Child from './Child.svelte';
</script>

<div class="card">hello</div>
<Child />

<style>
	@layer base, special;
	@layer special { div { color: rebeccapurple; } }
	@layer base { div { color: green; } }
	@starting-style { .card { height: 0; } }
	div { @apply --funky-div; background-color: red; }
</style>
