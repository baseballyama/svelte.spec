<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

<div>t</div><Child>t<p class="c">t</p><b slot="x">t</b></Child><i class="probe"></i>

<style>
	div ~ b {
		border-top-style: dotted;
	}
	div + p + b {
		border-right-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
