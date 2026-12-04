<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

<Child><p>t</p><i>t</i><p class="a">t</p><b slot="x">t</b></Child><Child>tt<div><div class="a"><i class="a">t</i><section class="c">t</section><div>t</div></div><i class="c">t</i><i>t</i></div><b slot="x">t</b></Child><i class="probe"></i>

<style>
	div + b {
		border-top-style: dotted;
	}
	.a + b + div {
		border-right-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
