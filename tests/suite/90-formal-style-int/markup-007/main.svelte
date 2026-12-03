<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

<Child>{#if off}<section><span class="b">t</span><div>t</div></section>{:else}{#if off}<p class="b">t</p>{@html "<em></em>"}{/if}{/if}{#each [] as _}{@html "<em></em>"}<i class="a">t</i>{/each}</Child><i>t</i><i class="probe"></i>

<style>
	i ~ i {
		border-top-style: dotted;
	}
	p > i i {
		border-right-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
