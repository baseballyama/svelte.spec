<script>
	import Child from './Child.svelte';
</script>

<div>
	<span class="plain">plain</span>
	<span class="k">k</span>
	<b>b</b>
	<Child />
</div>
<span class="outside">outside</span>
<b class="outside">outside</b>

<style>
	div {
		@media (min-width: 0px) {
			span { color: red; }
			& > b { color: red; }
			background-color: blue;
		}
	}
	:global(div span.k) { color: green; }
</style>
