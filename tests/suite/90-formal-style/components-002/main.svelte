<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

{#key on}<div class="c">t</div><Child><Child><b class="b">t</b><div>t</div></Child>{#each [1,2] as _}<em>t</em>{:else}<div>t</div>{/each}</Child>{/key}<i class="probe"></i>

<style>
	#y ~ em#x {
		border-top-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
