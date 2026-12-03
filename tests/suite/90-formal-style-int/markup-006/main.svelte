<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

<i class="a">t</i><p>t</p><i class="b">t</i><Child>{@html "<em></em>"}{@html "<em></em>"}{#each [1] as _}<i>t</i><span>t</span>{:else}{#each [1] as _}{@html "<em></em>"}{:else}{@html "<em></em>"}{/each}{/each}</Child><i class="probe"></i>

<style>
	.a + p {
		border-top-style: dotted;
	}
	.a + p + i {
		border-right-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
