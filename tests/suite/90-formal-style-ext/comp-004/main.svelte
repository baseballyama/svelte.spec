<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

<div class="a"><b class="a">t</b><Child><div class="b"><p class="a">t</p><p>t</p></div></Child></div>{#if on}<div class="a"><b class="a">t</b><p>t</p></div>{/if}<i class="probe"></i>

<style>
	b + div {
		border-top-style: dotted;
	}
	p ~ b ~ .a {
		border-right-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
