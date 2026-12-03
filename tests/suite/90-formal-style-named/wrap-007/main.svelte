<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

<section>t</section><Child>t<b slot="x">t</b></Child><i class="probe"></i>

<style>
	b ~ section ~ b {
		border-top-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
