<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

{@html "<em></em>"}<span class="b">t</span>{@html "<em></em>"}<Child><section><section>{@html "<em></em>"}</section><Child><div>t</div><i class="b">t</i><div class="b">t</div></Child><span class="a">t</span></section><p class="a">t</p></Child><i class="probe"></i>

<style>
	div + .b {
		border-top-style: dotted;
	}
	section div {
		border-right-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
