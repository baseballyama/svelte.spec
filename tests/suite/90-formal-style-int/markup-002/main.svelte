<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

<Child>{#each [1] as _}{@html "<em></em>"}{:else}<p>t</p>{/each}<p>t</p></Child>{#if on}<span class="a">t</span>{/if}<Child>{@html "<em></em>"}</Child><i class="probe"></i>

<style>
	p > span {
		border-top-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
