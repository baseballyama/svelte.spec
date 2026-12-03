<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

<p class="c">t</p><Child><b slot="x">t</b>t</Child><i class="probe"></i>

<style>
	b ~ b + b {
		border-top-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
