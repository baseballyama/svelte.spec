<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

<p>t</p><Child><p>t</p><b slot="x">t</b><i>t</i></Child><div><p class="a">t</p>{#if on}<span class="a">t</span>{/if}</div><div class="a">t</div><i class="probe"></i>

<style>
	p ~ i ~ div {
		border-top-style: dotted;
	}
	i ~ div {
		border-right-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
