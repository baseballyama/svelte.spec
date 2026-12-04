<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

<Child>t<b slot="x">t</b></Child><p class="a">t</p>t<Child><b slot="x">t</b><p class="c">t</p></Child><i class="probe"></i>

<style>
	b + p + p {
		border-top-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
