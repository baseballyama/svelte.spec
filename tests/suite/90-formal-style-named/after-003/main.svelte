<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

<Child><i>t</i><b slot="x">t</b></Child>t<Child><i class="a">t</i><div class="c">t</div><section class="a"><i class="c">t</i></section><b slot="x">t</b></Child><i class="probe"></i>

<style>
	i + b {
		border-top-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
