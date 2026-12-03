<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

<div class="a">t</div><Child>t{#if on}{#each [1,2] as _}{@html "<em></em>"}{:else}{@html "<em></em>"}{/each}{#each [1,2] as _}t{/each}{:else}{#each [1,2] as _}{@html "<em></em>"}<div class="a">t</div>{:else}<span>t</span>{/each}{/if}{@html "<em></em>"}</Child><i class="probe"></i>

<style>
	.a .a {
		border-top-style: dotted;
	}
	.a + div {
		border-right-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
