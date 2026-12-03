<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

<p class="a">t</p><Child>t<b slot="x">t</b></Child><Child>t<div><Child><i>t</i>tt<b slot="x">t</b></Child>t</div><b slot="x">t</b></Child><section class="a">t</section><i class="probe"></i>

<style>
	.a + div {
		border-top-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
