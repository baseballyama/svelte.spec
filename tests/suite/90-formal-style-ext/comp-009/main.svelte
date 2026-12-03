<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

{#each [] as _}{#if off}<b>t</b>{/if}{/each}<Child>t<section class="b"><div class="a"><b>t</b></div><b>t</b>t</section></Child><i class="probe"></i>

<style>
	.b + .a + .a {
		border-top-style: dotted;
	}
	.b ~ div + div {
		border-right-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
