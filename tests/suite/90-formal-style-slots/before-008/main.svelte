<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

<div class="c">t</div><span>t</span><Child><span>t</span><b slot="x">t</b></Child><p class="a">t</p><i class="probe"></i>

<style>
	.c ~ b {
		border-top-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
