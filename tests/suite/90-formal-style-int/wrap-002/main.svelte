<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

{#each [1,2] as _}<div class="b"><Child><div>t</div>t<i class="a">t</i><b slot="x">t</b></Child></div><p class="b">t</p>{/each}<div class="a">t</div><span class="a">t</span><i class="probe"></i>

<style>
	.b + .b + div {
		border-top-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
