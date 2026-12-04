<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

<p>t</p><i class="c">t</i><Child><section>t</section><p>t</p>{#each [1,2] as _}{#each [1] as _}<section class="c">t</section>{/each}<i>t</i>{/each}<b slot="x">t</b></Child><i class="probe"></i>

<style>
	i ~ b {
		border-top-style: dotted;
	}
	.c ~ b {
		border-right-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
