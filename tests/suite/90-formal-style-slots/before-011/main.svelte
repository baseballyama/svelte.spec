<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

<span>t</span><Child><p>t</p><b slot="x">t</b></Child><div><div>t</div></div><i class="probe"></i>

<style>
	p ~ i + b {
		border-top-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
