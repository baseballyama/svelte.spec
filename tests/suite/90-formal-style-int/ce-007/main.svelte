<script>
	let on = $state(true);
	let off = $state(false);
</script>

t<i class="a">t</i>t{#if off}{#if on}<x-el>t<p class="b" slot="y">t</p></x-el>{/if}{/if}<i class="probe"></i>

<style>
	.b ~ i {
		border-top-style: dotted;
	}
	i ~ .a {
		border-right-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
