<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

<p class="b">t</p><Child>{#each [1,2] as _}<i class="b">t</i><div class="a"><div class="a">t</div></div>{/each}<b slot="x">t</b></Child><i class="b">t</i><span class="b">t</span><i class="probe"></i>

<style>
	.b + i ~ i {
		border-top-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
