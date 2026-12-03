<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

<Child><b>t</b></Child><section><p>t</p><section class="b">t<b>t</b>{#if on}<section class="a">t</section>{/if}</section></section><section class="b">t</section><p class="a">t</p><i class="probe"></i>

<style>
	b ~ .b + .a {
		border-top-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
