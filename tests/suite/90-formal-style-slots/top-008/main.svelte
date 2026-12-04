<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

<i class="a">t</i><div class="a"><i>t</i><span class="a">t</span><div>t</div></div><Child>{#each [1] as _}<p>t</p>{/each}<b slot="x">t</b></Child><i class="probe"></i>

<style>
	.a + div + b {
		border-top-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
