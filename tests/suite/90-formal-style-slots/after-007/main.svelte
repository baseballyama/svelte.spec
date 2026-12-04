<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

<Child><span class="c">t</span><b slot="x">t</b></Child><span>t</span>t<i class="probe"></i>

<style>
	.c + b {
		border-top-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
