<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

<div class="b"><section><p class="a">t</p><section class="a"><span class="b">t</span></section></section><p>t</p></div><Child><span>t</span><p class="a">t</p>t</Child><i class="probe"></i>

<style>
	section > .a {
		border-top-style: dotted;
	}
	.b p {
		border-right-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
