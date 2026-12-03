<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

<p class="b">t</p><div><div class="a"><p>t</p><Child><p>t</p><i class="a">t</i>{@html "<em></em>"}</Child></div>{@html "<em></em>"}</div><i class="probe"></i>

<style>
	.b + div {
		border-top-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
