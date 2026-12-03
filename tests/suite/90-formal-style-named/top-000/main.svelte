<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

<Child><i class="c">t</i><b slot="x">t</b></Child><p>t</p><div class="a"><div><section>t<section class="c">t</section>t</section><p class="a">t</p></div></div><i class="probe"></i>

<style>
	div + p {
		border-top-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
