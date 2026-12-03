<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

<Child><i>t</i><b slot="x">t</b></Child>t<div class="a">t</div><i class="probe"></i>

<style>
	div + p {
		border-top-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
