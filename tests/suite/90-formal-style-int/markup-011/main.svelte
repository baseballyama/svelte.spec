<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

<span class="a">t</span>{@html "<em></em>"}<section>t</section><Child>{#each [1,2] as _}<i class="b">t</i>{:else}<p class="b">t</p>{/each}</Child><i class="probe"></i>

<style>
	.a ~ section ~ i {
		border-top-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
